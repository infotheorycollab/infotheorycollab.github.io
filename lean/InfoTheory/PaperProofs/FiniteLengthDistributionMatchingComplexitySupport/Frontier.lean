module

public import Mathlib.Tactic.LinearCombination
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Degree

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Finset Real Filter Topology
variable {α : Type*} [Fintype α]

namespace Frontier

/-- The two-atom smoothing constant is explicit so it can be controlled uniformly
when the center law depends on blocklength. -/
def smoothing (P : α → ℝ) (a b : α) :=
  4 * √(π / rate P (info P) a b) / min 1 (π / |info P a - info P b|)

theorem explicit_ball {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a b : α} (h : info P a ≠ info P b) (n : ℕ) (hn : 0 < n) (u : ℝ) :
    (∑ x, if |total (info P) n x - u| ≤ 1 then joint P n x else 0) ≤
    smoothing P a b / √(n:ℝ) := by
  let d := min 1 (π / |(info P) a - (info P) b|)
  have hdiff := abs_pos.mpr (sub_ne_zero.mpr h)
  have hd : 0 < d := lt_min zero_lt_one (div_pos pi_pos hdiff)
  have hc : 0 < rate P (info P) a b :=
    mul_pos (div_pos (mul_pos (hp a) (hp b)) (by positivity))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  unfold smoothing
  apply le_of_mul_le_mul_left _ (show 0 < d^2 / 4 by positivity)
  calc
    _ ≤ ∑ x, joint P n x * triangle d (total (info P) n x - u) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      split
      · rename_i hw
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (triangle_lower hd (min_le_left _ _) hw)
          (joint_pos hp _ _).le
      · rw [mul_zero]
        exact mul_nonneg (joint_pos hp _ _).le (triangle_nonneg _ _)
    _ ≤ _ := by
      have hsz := (le_div_iff₀ hdiff).mp (show d ≤ π / |(info P) a - (info P) b| from min_le_right _ _)
      refine (expected_triangle hp hs h hd hsz hn u).trans_eq ?_
      rw [show π / (n*rate P (info P) a b) = (π / rate P (info P) a b) / n by ring,
        Real.sqrt_div (show 0 ≤ π / rate P (info P) a b by positivity)]
      field_simp
      rfl

theorem kl_floor {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a b : α} (hab : info P a ≠ info P b) {n k : ℕ} (hn : 0 < n)
    {f : Bits k → Fin n → α} (hf : Function.Injective f) :
    logb 2 n / 2 - 4*smoothing P a b ≤ kl (out f) (joint P n) := by
  classical
  let C := smoothing P a b
  have hb := explicit_ball hp hs hab
  have hC : 0 ≤ C := by unfold C smoothing; positivity
  have hdef (u : ℝ) : (∑ x, max (u - total (info P) n x) 0) ≤
      4*C * (2:ℝ)^u / √(n:ℝ) := by
    let S := total (info P) n
    let N := (univ.sup fun x => ⌊u-S x⌋₊) + 1
    have hN (x) : ⌊u-S x⌋₊ < N := Nat.lt_succ_of_le (le_sup (f := fun x => ⌊u-S x⌋₊) (mem_univ x))
    apply (sum_le_sum (fun x _ => deficit_shell (S x) u _ (joint_pos hp n x)
      (exp_mass hp n x) (hN x))).trans
    rw [sum_comm]
    simp_rw [← mul_sum]
    apply (sum_le_sum (s := range N) fun m _ => mul_le_mul_of_nonneg_left (hb n hn (u - m))
      (show 0 ≤ (((m:ℝ)+1)/2^m * (2:ℝ)^u) by positivity)).trans
    rw [← sum_mul, ← sum_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (triangle_series N) (by positivity : 0 ≤ (2:ℝ)^u)) (by positivity : 0 ≤ C / √(n:ℝ))).trans_eq ?_
    ring

  have hu : avg (fun z => max (center k n - total (info P) n (f z)) 0) ≤ 4*C := by
    let g (x : Fin n → α) := max (center k n - total (info P) n x) 0
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^k)).mpr
    calc
      _ = ∑ x ∈ univ.image f, g x := (sum_image hf.injOn).symm
      _ ≤ ∑ x, g x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
      _ ≤ _ := by
        refine (hdef (center k n)).trans_eq ?_
        rw [center_exp k hn]
        field_simp

  have hh := sum_le_sum (s := univ) fun z =>
    fun _ => le_max_left (center k n - total (info P) n (f z)) 0
  have hl := (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^k)).trans hu
  rw [sum_sub_distrib,sub_div] at hl
  have he := avg_const k (center k n)
  rw [kl_identity hp hf]
  unfold avg at he ⊢
  unfold center at he hl
  change logb 2 n / 2 - 4*C ≤ _
  linarith

/-- Center the log-partition function first, so the linear term vanishes. -/
def z (P : α → ℝ) (x : α) := log 2 * (info P x - entropy P)
def Z (P : α → ℝ) (δ : ℝ) := ∑ x, P x * exp (δ * z P x)
def Q (P : α → ℝ) (δ : ℝ) (x : α) := P x * exp (δ * z P x) / Z P δ

theorem Z_pos {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (δ : ℝ) : 0 < Z P δ := by
  have h : (univ : Finset α).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hs
    exact zero_ne_one hs
  exact sum_pos (fun i _ => mul_pos (hp i) (exp_pos _)) h

theorem Q_pos {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (δ : ℝ) (x : α) : 0 < Q P δ x :=
  div_pos (mul_pos (hp x) (exp_pos _)) (Z_pos hp hs δ)

theorem Q_sum {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (δ : ℝ) : ∑ x, Q P δ x = 1 := by
  unfold Q
  rw [← sum_div]
  exact div_self (Z_pos hp hs δ).ne'

theorem Q_limit {P : α → ℝ} (hs : ∑ x, P x = 1) (a : α) :
    Tendsto (fun δ => Q P δ a) (𝓝 0) (𝓝 (P a)) := by
  have hz : Z P 0 = 1 := by simp [Z,hs]
  have he : Q P 0 a = P a := by simp [Q,hz]
  rw [← he]
  apply ContinuousAt.tendsto
  unfold Q
  exact ContinuousAt.div (by fun_prop) (by unfold Z; fun_prop) (by exact hz.trans_ne one_ne_zero)

theorem uniform_floor {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) :
    ∃ C : ℝ, ∀ᶠ δ in 𝓝 (0:ℝ), ∀ {n k : ℕ}, 0 < n → ∀ f : Bits k → Fin n → α,
      Function.Injective f → logb 2 n / 2 - C ≤ kl (out f) (joint (Q P δ) n) := by
  obtain ⟨a,b,hab⟩ := spread hs hv
  have hi (i : α) : Tendsto (fun δ => info (Q P δ) i) (𝓝 0) (𝓝 (info P i)) :=
    ((Q_limit hs i).logb (hp i).ne').neg
  have he := (hi a).sub (hi b)
  have h₀ := sub_ne_zero.mpr hab
  have hr : 0 < rate P (info P) a b := by
    unfold rate
    exact mul_pos (div_pos (mul_pos (hp _) (hp _)) (by positivity)) (sq_pos_of_ne_zero h₀)
  have ht : Tendsto (fun δ => rate (Q P δ) (info (Q P δ)) a b)
      (𝓝 0) (𝓝 (rate P (info P) a b)) :=
    (((Q_limit hs a).mul (Q_limit hs b)).div_const _).mul (he.pow 2)
  have hd : 0 < min 1 (π / |info P a - info P b|) :=
    lt_min zero_lt_one (div_pos pi_pos (abs_pos.mpr h₀))
  have hm : Tendsto (fun δ => smoothing (Q P δ) a b) (𝓝 0) (𝓝 (smoothing P a b)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.div ht hr.ne').sqrt).div
      (tendsto_const_nhds.min (tendsto_const_nhds.div he.abs (abs_ne_zero.mpr h₀))) hd.ne'
  refine ⟨4*(smoothing P a b + 1),?_⟩
  filter_upwards [he.eventually (eventually_ne_nhds h₀),
    hm.eventually (gt_mem_nhds (lt_add_one _))] with δ hne hle
  intro n k hn f hf
  have hh := kl_floor (Q_pos hp hs δ) (Q_sum hp hs δ) (sub_ne_zero.mp hne) hn hf
  change smoothing (Q P δ) a b < _ at hle
  linarith

theorem log_partition {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ δ in 𝓝 (0:ℝ),
      logb 2 (Z P δ) ≤ log 2 * dispersion P / 2 * δ^2 + B * |δ|^3 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let B := ∑ x, P x * |z P x|^3
  have hb : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (hp i).le (by positivity)
  have h0 : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x, |δ*z P x| ≤ 1 := by
    apply eventually_all.mpr
    intro x
    have ht : ContinuousAt (fun δ => |δ*z P x|) 0 := by fun_prop
    exact (ht.eventually (gt_mem_nhds (by simp))).mono fun _ h => h.le
  refine ⟨B/log 2,by positivity,?_⟩
  filter_upwards [h0] with δ hδ
  have h (x : α) : P x * exp (δ*z P x) ≤ P x +
      (δ*log 2)*(P x*info P x) - (δ*log 2*entropy P)*P x +
      ((log 2)^2*δ^2/2)*(P x*(info P x-entropy P)^2) + |δ|^3*(P x*|z P x|^3) := by
    have hx := (abs_le.mp (Real.exp_bound (hδ x) (by decide : 0 < 3))).2
    rw [abs_mul] at hx
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    have h' := mul_le_mul_of_nonneg_left hx (hp x).le
    have h'' : 0 ≤ P x*|δ|^3*|z P x|^3 := mul_nonneg (mul_nonneg (hp x).le (by positivity)) (by positivity)
    unfold z at h' h'' ⊢
    linarith only [h',h'']
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,hs] at hh
  change Z P δ ≤ 1 + _ * entropy P - _ * 1 + _ * dispersion P + |δ|^3*B at hh
  have hl := log_le_sub_one_of_pos (Z_pos hp hs δ)
  rw [logb,div_le_iff₀ h2,add_mul, mul_right_comm (B / log 2),div_mul_cancel₀ _ h2.ne']
  linarith only [hh,hl]

theorem Q_info {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (δ : ℝ) (x : α) :
    info (Q P δ) x = (1-δ)*info P x + (δ * entropy P + logb 2 (Z P δ)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold info Q
  rw [logb_div (mul_pos (hp x) (exp_pos _)).ne' (Z_pos hp hs δ).ne',
    logb_mul (hp x).ne' (exp_pos _).ne']
  unfold z info logb
  rw [log_exp]
  field_simp
  ring

theorem Q_change {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (δ : ℝ) {n k : ℕ} {f : Bits k → Fin n → α} (hf : Function.Injective f) :
    kl (out f) (joint (Q P δ) n) =
      (1-δ)*kl (out f) (joint P n) - δ*(k-n*entropy P) + n*logb 2 (Z P δ) := by
  rw [kl_identity (Q_pos hp hs δ) hf,kl_identity hp hf]
  have h (x : Fin n → α) : total (info (Q P δ)) n x =
      (1-δ)*total (info P) n x + n*(δ * entropy P + logb 2 (Z P δ)) := by
    simp [total,Q_info hp hs,sum_add_distrib,mul_sum,mul_add]
  have he := avg_const k (n*(δ * entropy P + logb 2 (Z P δ)))
  simp_rw [h]
  unfold avg at *
  rw [sum_add_distrib,← mul_sum,add_div,he]
  ring

theorem radius {L n : ℝ} (hl : 0 < L) (hn : 0 < n) (hc : L^3 ≤ n) :
    √(L/n) ≤ 1/L := by
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  field_simp
  exact hc

theorem small_tilt (d : ℝ) :
    Tendsto (fun n : ℕ => d * √(logb 2 n / n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 1/logb 2 n) atTop (𝓝 0) := by
    convert log_n_large.inv_tendsto_atTop using 1
    ext n
    simp only [one_div,Pi.inv_apply]
  have hh : Tendsto (fun n : ℕ => √(logb 2 n / n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun n => sqrt_nonneg _) ?_
    filter_upwards [log_cube,log_n_large.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with n hn hl hn'
    exact radius hl (by positivity) hn
  simpa using hh.const_mul d

theorem optimize {n L a c H k B C : ℝ} (hn : 0 < n) (hl : 0 < L) (_hc : 0 < c)
    (_ha : 0 < a) (hb : 0 ≤ B) (hcube : L^3 ≤ n) {d W : ℝ}
    (hd : 0 < d) (hd' : d*W=2*c) (ha' : a*d^2=c)
    (h : d*√(L/n)*(k-n*H) ≤ c*L + a*n*(d*√(L/n))^2 + B*n*(d*√(L/n))^3 + C) :
    k/n ≤ H + W*√(L/n) + ((B*d^3 + C)/d)/√(n*L) := by
  have he : n*(√(L/n))^2 = L := by rw [sq_sqrt (by positivity)];field_simp
  have hh : n*√(L/n) = √(n*L) := by
    rw [sqrt_div hl.le, sqrt_mul hn.le]
    field_simp
    rw [sq_sqrt hn.le]

  have h₃ : B*n*(d*√(L/n))^3 ≤ B*d^3 := by
    calc
      _ = B*d^3 * (L*√(L/n)) := by linear_combination B*d^3*√(L/n)*he
      _ ≤ B*d^3 * (L*(1/L)) := by gcongr; exact radius hl hn hcube
      _ = _ := by field_simp
  have h₂ : a*n*(d*√(L/n))^2 = c*L := by
    rw [← ha']
    linear_combination a*d^2*he
  rw [h₂] at h
  apply le_of_mul_le_mul_left _ (show 0 < d*√(L/n)*n by positivity)
  rw [mul_add,mul_add]
  have h₄ : d*√(L/n)*n*(W*√(L/n)) = 2*c*L := by
    rw [← hd']
    linear_combination d*W*he
  have h₅ : d*√(L/n)*n*(((B*d^3+C)/d)/√(n*L)) = B*d^3+C := by
    rw [← hh]
    field_simp
  rw [h₄,h₅,mul_assoc _ n (k/n),mul_div_cancel₀ _ hn.ne']
  linarith only [h,h₃]

/-- Sharp unconstrained f2f converse, uniform over all injective maps.
All logarithms in the normalized rate and the remainder are base two. -/
theorem converse {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) {c : ℝ} (hc : 1/2 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (f : Bits k → Fin n → α),
      Function.Injective f → kl (out f) (joint P n) ≤ c*logb 2 n →
      k/(n:ℝ) ≤ entropy P + √(2 * log 2 * dispersion P * (c - 1/2))*√(logb 2 n / n) +
        K/√(n*logb 2 n) := by
  obtain ⟨B,hB,hb⟩ := log_partition hp hs
  obtain ⟨C,hc'⟩ := uniform_floor hp hs hv
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h₀ : 0 < c - 1/2 := by linarith
  let W := √(2 * log 2 * dispersion P * (c - 1/2))
  let d := 2*(c-1/2)/W
  have hw : 0 < W := by unfold W; positivity
  have hd : 0 < d := by unfold d; positivity
  have he : d*W=2*(c-1/2) := div_mul_cancel₀ _ hw.ne'
  have ha : log 2 * dispersion P / 2 * d^2 = c-1/2 := by
    unfold d
    rw [div_pow,show W^2 = 2*log 2*dispersion P*(c-1/2) from sq_sqrt (by positivity)]
    field_simp

  refine ⟨(B*d^3+(|C|+1))/d,by positivity,?_⟩
  filter_upwards [log_cube,log_n_large.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0, (small_tilt d).eventually hc', (small_tilt d).eventually hb,
    (small_tilt d).eventually (gt_mem_nhds zero_lt_one)] with n hcube hl hn hu ht ht'
  intro k f hf hx
  change 0 < logb 2 n at hl
  apply optimize (by positivity) hl h₀ (by positivity) hB hcube hd he ha
  let δ := d * √(logb 2 n/n)
  have hd' : 0 < δ := by unfold δ; positivity
  have he' := hu hn f hf
  rw [Q_change hp hs _ hf] at he'
  change logb 2 (Z P δ) ≤ log 2 * dispersion P / 2 * δ^2 + B * |δ|^3 at ht
  rw [abs_of_nonneg hd'.le] at ht
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'.le)
  have h₃ : 0 ≤ δ*c*logb 2 n := by
    have : 0 < c := by linarith
    positivity
  unfold δ at h₃
  linarith only [hh,h₁,h₃,he',le_abs_self C]

/-- One-sided exponential bound for the same log-partition function,
now evaluated on the negative side. -/
theorem lower_chernoff {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {δ : ℝ} (hd : 0 < δ) (n : ℕ) (R : ℝ) :
    (∑ x ∈ univ.filter (fun x => total (info P) n x < n*entropy P - R), joint P n x) ≤
      (2:ℝ)^(n * logb 2 (Z P (-δ)) - δ*R) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have he : ∑ x, joint P n x * exp (-δ*total (z P) n x) = (Z P (-δ))^n := by
    simp only [joint,total,mul_sum,Real.exp_sum,←prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) x => P x * exp (-δ*z P x))]
    simp [Z]
  rw [rpow_sub (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity),sum_mul,
    mul_comm (n:ℝ) (logb 2 _),rpow_mul (by norm_num : (0:ℝ) ≤ 2) (logb 2 _) (n:ℝ),
    rpow_logb (by norm_num) (by norm_num) (Z_pos hp hs _),rpow_natCast,←he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun x => total (info P) n x < n*entropy P - R) _)
    (fun x _ _ => mul_nonneg (joint_pos hp _ _).le (exp_pos _).le))
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (joint_pos hp _ _).le
  have hz : total (z P) n x = log 2 * (total (info P) n x - n*entropy P) := by
    simp [total,z,← mul_sum,sum_sub_distrib]
  rw [hz,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le (mul_pos h2 hd).le
  linarith only [h]

/-- Fixed polynomial tail exponents for the self-information gate in HSPM.
The threshold has the exact square-root coefficient. -/
theorem lower_tail {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (∑ x ∈ univ.filter (fun x => total (info P) n x <
        n*entropy P - √(2*c*dispersion P*n*log n)), joint P n x) ≤ K*(n:ℝ)^(-c) := by
  obtain ⟨B,hB,hb⟩ := log_partition hp hs
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let W := √(2 * log 2 * dispersion P * c)
  let d := 2*c/W
  have hw : 0 < W := by unfold W; positivity
  have hd : 0 < d := by unfold d; positivity
  have he : d*W=2*c := div_mul_cancel₀ _ hw.ne'
  have ha : log 2 * dispersion P / 2 * d^2 = c := by
    unfold d
    rw [div_pow,show W^2 = 2*log 2*dispersion P*c from sq_sqrt (by positivity)]
    field_simp

  have hh : Tendsto (fun n : ℕ => -(d*√(logb 2 n/n))) atTop (𝓝 0) := by
    simpa using (small_tilt d).neg
  refine ⟨(2:ℝ)^(B*d^3),by positivity,?_⟩
  filter_upwards [log_cube,log_n_large.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0,hh.eventually hb] with n hcube hl hn ht
  let L := logb 2 n
  change 0 < L at hl
  have hn' : (0:ℝ)<n := by positivity
  let δ := d*√(L/n)
  have hd' : 0 < δ := by unfold δ; positivity
  apply (lower_chernoff hp hs hd' n _).trans
  rw [show (n:ℝ)^(-c) = (2:ℝ)^(L*(-c)) by
        rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_logb (by norm_num) (by norm_num) hn'],
      ← rpow_add (by norm_num : (0:ℝ) < 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  change logb 2 (Z P (-δ)) ≤ log 2 * dispersion P / 2 * (-δ)^2 + B * |-δ|^3 at ht
  rw [abs_neg,abs_of_nonneg hd'.le,neg_sq] at ht
  have hq : (n:ℝ)*(√(L/n))^2 = L := by rw [sq_sqrt (by positivity)]; field_simp
  have h₁ : δ*√(2*c*dispersion P*n*log n) = 2*c*L := by
    have hu : √(2*c*dispersion P*n*log n) = W*(n*√(L/n)) := by
      have hw' : W^2 = 2*log 2*dispersion P*c := sq_sqrt (by positivity)
      apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
      have hh' : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
      rw [sq_sqrt (by positivity),mul_pow,hw',mul_pow,sq_sqrt (by positivity)]
      unfold L logb
      field_simp

    rw [hu,←he]
    unfold δ
    linear_combination d*W*hq
  have h₂ : n*(log 2*dispersion P/2*δ^2) = c*L := by
    rw [← ha]
    unfold δ
    linear_combination log 2*dispersion P/2*d^2*hq
  have h₃ : n*(B*δ^3) ≤ B*d^3 := by
    unfold δ
    calc
      _ = B*d^3 * (L*√(L/n)) := by linear_combination B*d^3*√(L/n)*hq
      _ ≤ B*d^3 * (L*(1/L)) := by gcongr; exact radius hl hn' hcube
      _ = _ := by field_simp
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left ht hn'.le]

/-- Centered first moment of the tilted law before normalization. -/
def shift (P : α → ℝ) (δ : ℝ) := ∑ x, P x * exp (δ*z P x) * z P x

theorem zero_mean {P : α → ℝ} (hs : ∑ x, P x = 1) : ∑ x, P x*z P x = 0 := by
  simp only [z,mul_left_comm (P _) (log 2),← mul_sum,mul_sub,sum_sub_distrib,← sum_mul,hs,
    one_mul,entropy,sub_self]

theorem square_mean (P : α → ℝ) : ∑ x, P x*(z P x)^2 = (log 2)^2 * dispersion P := by
  simp only [z,mul_pow,mul_left_comm (P _) ((log 2)^2),←mul_sum,dispersion]

theorem Z_one {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1) (δ : ℝ) :
    1 ≤ Z P δ := by
  have h := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (add_one_le_exp (δ*z P x)) (hp x).le
  simpa only [mul_add,mul_one,mul_left_comm (P _) δ,sum_add_distrib,←mul_sum,
    zero_mean hs,hs,mul_zero,zero_add,Z] using h

def moment (P : α → ℝ) := ∑ x, P x * |z P x|^3

theorem shift_bound {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hδ : ∀ x, |δ*z P x| ≤ 1) :
    |shift P δ - δ * ((log 2)^2 * dispersion P)| ≤ δ^2 * moment P ∧
    |Z P δ - 1 - δ^2 * ((log 2)^2 * dispersion P) / 2| ≤ δ^3 * moment P := by
  have hh (x : α) : |P x * exp (δ*z P x) * z P x - P x*z P x - δ*(P x*(z P x)^2)| ≤
      δ^2 * (P x*|z P x|^3) := by
    rw [show P x * exp (δ*z P x) * z P x - P x*z P x - δ*(P x*(z P x)^2) =
      P x*(exp (δ*z P x)-1-δ*z P x)*z P x by ring,
      abs_mul,abs_mul,abs_of_pos (hp x)]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_exp_sub_one_sub_id_le (hδ x)) (hp x).le) (abs_nonneg _))
    rw [mul_pow,← sq_abs (z P x)]
    exact le_of_eq (by ring)
  have hl (x : α) : |P x * exp (δ*z P x) - P x - δ*(P x*z P x) -
      δ^2 / 2 * (P x*(z P x)^2)| ≤ δ^3 * (P x*|z P x|^3) := by
    have h := Real.exp_bound (hδ x) (by decide : 0 < 3)
    rw [abs_mul,abs_of_nonneg hd] at h
    norm_num [sum_range_succ,Nat.factorial] at h
    rw [show P x * exp (δ*z P x) - P x - δ*(P x*z P x) - δ^2 / 2 * (P x*(z P x)^2) =
      P x*(exp (δ*z P x)-(1+δ*z P x + (δ*z P x)^2/2)) by ring,
      abs_mul,abs_of_pos (hp x)]
    have h' := mul_le_mul_of_nonneg_left h (hp x).le
    have ht : 0 ≤ P x*δ^3*|z P x|^3 := mul_nonneg (mul_nonneg (hp x).le (by positivity)) (by positivity)
    linarith only [ht,h']
  have hu := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun x _ => hh x))
  have hv := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun x _ => hl x))
  simp only [sum_sub_distrib,←mul_sum,square_mean,zero_mean hs,hs,sub_zero,mul_zero] at hu hv
  refine ⟨hu,?_⟩
  rw [div_mul_eq_mul_div] at hv
  exact hv

theorem kl_shift {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1) (δ : ℝ) :
    log 2 * kl (Q P δ) P = δ * shift P δ / Z P δ - log (Z P δ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have he (x) : log 2*(Q P δ x * logb 2 (Q P δ x/P x)) =
      δ*(P x * exp (δ*z P x) * z P x)/Z P δ - Q P δ x*log (Z P δ) := by
    have hx : Q P δ x/P x = exp (δ*z P x)/Z P δ := by
      have h := hp x
      unfold Q
      field_simp
    rw [hx,logb,log_div (exp_pos _).ne' (Z_pos hp hs δ).ne',log_exp]
    unfold Q
    field_simp

  unfold kl
  rw [mul_sum]
  simp only [he,sum_sub_distrib,←sum_mul,Q_sum hp hs,one_mul,←sum_div,←mul_sum,shift]

theorem H_shift {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1) (δ : ℝ) :
    log 2 * (entropy (Q P δ) - entropy P + kl (Q P δ) P) * Z P δ = shift P δ := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hz := Z_pos hp hs δ
  have he (x) : log 2 * (Q P δ x * info (Q P δ) x - Q P δ x*entropy P +
      Q P δ x * logb 2 (Q P δ x/P x)) * Z P δ = P x * exp (δ*z P x) * z P x := by
    rw [logb_div (Q_pos hp hs δ x).ne' (hp x).ne']
    unfold Q z info logb
    field_simp
    ring
  have h := sum_congr (s₁ := univ) rfl fun x _ => he x
  rw [← sum_mul,← mul_sum,sum_add_distrib,sum_sub_distrib,← sum_mul,Q_sum hp hs,one_mul] at h
  exact h

theorem calculus {δ a B S D H Z : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ B) (hz : 1 ≤ Z)
    (hS : |S-δ*a| ≤ δ^2*B) (hZ : |Z-1-δ^2*a/2| ≤ δ^3*B)
    (hD : D = δ*S/Z - log Z) (hH : (H+D)*Z = S) :
    D ≤ δ^2*a/2 + 2*δ^3*B ∧
    δ*a - δ^2*(B+a*(a+B)+a/2+2*B) ≤ H := by
  have hz' : 0 < Z := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hz')
  rw [log_inv] at hh
  have h₀ : -(log Z)*Z ≤ 1-Z := by
    have h := mul_le_mul_of_nonneg_right hh hz'.le
    rw [sub_mul,inv_mul_cancel₀ hz'.ne'] at h
    linarith
  have h₁ : D*Z ≤ δ^2*a/2 + 2*δ^3*B := by
    rw [hD,sub_mul,div_mul_cancel₀ _ hz'.ne']
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hS).2 hd,(abs_le.mp hZ).1,h₀]
  have h₂ : δ^3*B ≤ δ^2*B := by
    rw [pow_succ]
    gcongr
    exact mul_le_of_le_one_right (sq_nonneg _) hd'
  have h₃ : Z-1 ≤ δ^2*(a+B) := by
    linarith only [(abs_le.mp hZ).2,h₂,mul_nonneg (sq_nonneg δ) ha.le]
  have h₄ : δ*a*(Z-1) ≤ δ^2*(a*(a+B)) := by
    apply le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ δ*a))
    rw [mul_assoc]
    simpa only [mul_left_comm a (δ^2),one_mul] using
      mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ a*(δ^2*(a+B)))
  constructor
  · apply le_of_mul_le_mul_right _ hz'
    exact h₁.trans (le_mul_of_one_le_right (by positivity) hz)
  apply le_of_mul_le_mul_right _ hz'
  have h₅ := le_mul_of_one_le_right
    (by positivity : 0 ≤ δ^2*(B+a*(a+B)+a/2+2*B)) hz
  linarith only [h₅,h₄,hH,h₁,h₂,(abs_le.mp hS).1]

theorem expansion {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ δ in 𝓝 (0:ℝ), 0 ≤ δ →
      kl (Q P δ) P ≤ log 2*dispersion P/2 * δ^2 + A*δ^3 ∧
      entropy P + log 2*dispersion P * δ - B*δ^2 ≤ entropy (Q P δ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let a := (log 2)^2*dispersion P
  have ha : 0 < a := by unfold a; positivity
  let m := moment P
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hp i).le (by positivity)
  let B := m+a*(a+m)+a/2+2*m
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨2*m/log 2,B/log 2,by positivity,by positivity,?_⟩
  have h0 : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x, |δ*z P x| ≤ 1 := by
    apply eventually_all.mpr
    intro x
    have ht : ContinuousAt (fun δ => |δ*z P x|) 0 := by fun_prop
    exact (ht.tendsto.eventually (gt_mem_nhds (by simp))).mono fun _ h => h.le
  filter_upwards [h0,gt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with δ hδ hd'
  intro hd
  obtain ⟨hS,hZ⟩ := shift_bound hp hs hd hδ
  have hH := H_shift hp hs δ
  rw [mul_add] at hH
  obtain ⟨h₁,h₂⟩ := calculus hd hd'.le ha hm (Z_one hp hs δ) hS hZ (kl_shift hp hs δ) hH
  constructor
  · apply le_of_mul_le_mul_left _ h2
    rw [mul_add,←mul_assoc (log 2) (2*m/log 2),mul_div_cancel₀ _ h2.ne']
    unfold a at h₁
    linarith only [h₁]
  apply le_of_mul_le_mul_left _ h2
  rw [mul_sub,←mul_assoc (log 2) (B/log 2),mul_div_cancel₀ _ h2.ne']
  change δ*a-δ^2*B ≤ _ at h₂
  unfold a at h₂
  linarith only [h₂]

theorem schedule {L n a b A B C d W u : ℝ}
    (hn : 0 < n) (hl : 1 ≤ L) (hcube : L^3 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : 0 < d) (_hw : 0 < W) (hu : 0 ≤ u) (hu' : u ≤ L)
    (he : a*d^2=b) (he' : 2*a*d=W) (he'' : b*u=A*d^3+C)
    {δ : ℝ} (hδ : δ = (1-u/L)*d*√(L/n)) :
    n*(a*δ^2 + A*δ^3) + C ≤ b*L ∧
    W*√(L/n) - (W*u+B*d^2+1+C)/√(n*L) ≤
      2*a*δ-B*δ^2-L/(2*n)-C/n := by
  have hl' : 0 < L := by linarith
  let r := √(L/n)
  let t := 1-u/L
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_one hl').mpr hu')
  have ht' : t ≤ 1 := sub_le_self _ (by positivity)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/L := radius hl' hn hcube
  have he₀ : n*r^2 = L := by unfold r; rw [sq_sqrt (by positivity)];field_simp
  have he₁ : n*r = √(n*L) := by
    unfold r
    rw [sqrt_div hl'.le,sqrt_mul hn.le]
    field_simp
    rw [sq_sqrt hn.le]

  change δ = t*d*r at hδ
  have hd₀ : 0 ≤ δ := by rw [hδ]; positivity
  have hd₁ : δ ≤ d*r := by
    rw [hδ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hd.le ht') hr.le
  have hr₂ : L*r ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ hl').mp hr'
  have h₁ : n*(a*δ^2) ≤ b*L - b*u := by
    calc
      _ = t^2*b*L := by rw [hδ,← he];linear_combination a*t^2*d^2*he₀
      _ ≤ t*b*L := by gcongr; exact pow_le_of_le_one ht ht' (by decide : 2 ≠ 0)
      _ = _ := by unfold t;field_simp
  have h₂ : n*(A*δ^3) ≤ A*d^3 := by
    calc
      _ ≤ n*(A*(d*r)^3) := by gcongr
      _ = A*d^3*(L*r) := by linear_combination A*d^3*r*he₀
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hr₂
  constructor
  · linarith only [h₁,h₂,he'']
  rw [← he₁]
  change W*r-_ ≤ _
  have h₃ : n*r*(W*r-2*a*δ) = W*u := by
    rw [hδ,←he']
    calc
      _ = 2*a*d*(1-t)*(n*r^2) := by ring
      _ = _ := by rw [he₀];unfold t;field_simp;ring
  have h₄ : n*r*(B*δ^2) ≤ B*d^2 := by
    calc
      _ ≤ n*r*(B*(d*r)^2) := by gcongr
      _ = B*d^2*(L*r) := by linear_combination B*d^2*r*he₀
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hr₂
  have h₅ : n*r*(L/(2*n)) ≤ 1 := by field_simp;linarith
  have h₆ : n*r*(C/n) ≤ C := by
    have hr₁ : r ≤ 1 := hr'.trans ((div_le_one hl').mpr hl)
    rw [mul_comm n r,mul_assoc,mul_div_cancel₀ _ hn.ne']
    exact mul_le_of_le_one_left hC hr₁
  apply le_of_mul_le_mul_left _ (show 0 < n*r by positivity)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
  linarith only [h₃,h₄,h₅,h₆]

/-- Tilt selection with common constant slack in the shell rate and
divergence budgets. Geometric shell realization is a separate question. -/
theorem tilted_center {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hv : 0 < dispersion P) {c C : ℝ} (hc : 1/2 < c) (hC : 0 ≤ C)
    (G : ℝ → Prop) (hg : ∀ᶠ δ in 𝓝 (0:ℝ), G δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ δ : ℝ, 0 ≤ δ ∧ G δ ∧
      n*kl (Q P δ) P+logb 2 n/2+C ≤ c*logb 2 n ∧
      entropy P+√(2*log 2*dispersion P*(c-1/2))*√(logb 2 n/n)-K/√(n*logb 2 n) ≤
        entropy (Q P δ)-logb 2 n/(2*n)-C/n := by
  obtain ⟨A,B,hA,hB,he⟩ := expansion hp hs hv
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let b := c-1/2
  have hb : 0 < b := by unfold b; linarith
  let a := log 2*dispersion P/2
  have ha : 0 < a := by unfold a; positivity
  let W := √(2*log 2*dispersion P*b)
  have hw : 0 < W := by unfold W; positivity
  let d := 2*b/W
  have hd : 0 < d := by unfold d; positivity
  let u := (A*d^3+C)/b
  have hu : 0 ≤ u := by unfold u;positivity
  have he₀ : a*d^2=b := by
    unfold a d
    rw [div_pow,show W^2 = 2*log 2*dispersion P*b from sq_sqrt (by positivity)]
    field_simp

  have he₁ : 2*a*d=W := by
    have h := show d*W=2*b from div_mul_cancel₀ _ hw.ne'
    apply mul_right_cancel₀ hd.ne'
    linarith only [h,he₀]
  have he₂ : b*u=A*d^3+C := mul_div_cancel₀ _ hb.ne'
  let δ := fun n : ℕ => (1-u/logb 2 n)*d*√(logb 2 n/n)
  have ht : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (log_n_large.inv_tendsto_atTop.const_mul u)
    simpa only [δ,div_eq_mul_inv,mul_assoc,mul_zero,Pi.inv_apply] using h.mul (small_tilt d)
  refine ⟨W*u+B*d^2+1+C,by positivity,?_⟩
  filter_upwards [log_cube,log_n_large.eventually (eventually_ge_atTop 1),
    log_n_large.eventually (eventually_ge_atTop u),eventually_gt_atTop 0,
    ht.eventually he,ht.eventually hg] with n hcube hl hu' hn hh hg'
  change 1 ≤ logb 2 n at hl
  have hδ : 0 ≤ δ n := by
    have h : 0 ≤ 1-u/logb 2 n := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hu')
    unfold δ
    positivity
  refine ⟨δ n,hδ,hg',?_⟩
  obtain ⟨h₁,h₂⟩ := hh hδ
  obtain ⟨h₃,h₄⟩ := schedule (by positivity : (0:ℝ)<n) hl hcube ha hb hA hB hC hd hw hu hu'
    he₀ he₁ he₂ (δ := δ n) rfl
  constructor
  · change kl _ _ ≤ a*_ + _ at h₁
    unfold b at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n:ℝ))]
  · change entropy P+W*_ - _ ≤ _
    unfold a at h₄
    linarith only [h₂,h₄]

end Frontier
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end
