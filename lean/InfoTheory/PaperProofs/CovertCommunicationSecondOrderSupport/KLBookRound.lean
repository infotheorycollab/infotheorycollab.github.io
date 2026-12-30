import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookInterior

/-! Rounding the subcapacity throughput. Both remainders are bounded by
a constant times n^(1/4), including the key normalization. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

private theorem rootGap {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x-y| ≤ L) :
    |√x-√y| ≤ √L := by
  apply Real.abs_le_sqrt
  rcases le_total x y with hxy|hyx
  · have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hxy) (sqrt_nonneg x)
    nlinarith only [he,sq_sqrt hx,sq_sqrt hy,(abs_le.mp h).1]
  have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hyx) (sqrt_nonneg y)
  nlinarith only [he,sq_sqrt hx,sq_sqrt hy,(abs_le.mp h).2]

theorem klBook_round {a D V P H : ℝ} (ha : 0 < a) (hd : 0 < D)
    (hv : 0 < V) (hp : 0 < P) (hh : 0 < H) (U ε : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∃ w : ℕ, w ≤ n ∧ (w:ℝ) ≤ a*√n ∧ a*√n ≤ (w:ℝ)+1 ∧
      ∀ m k : ℝ, |m - binaryRate D U ε w| ≤ P → |k - √(V*w*log w)| ≤ H*√w →
        |m-a*D*√n| ≤ C*(n:ℝ)^(1/4:ℝ) ∧
        |k-√(a*V/2)*((n:ℝ)^(1/4:ℝ)*√(log n))| ≤ C*(n:ℝ)^(1/4:ℝ) := by
  let b := √U * gaussQinv (1-ε)
  let L := |log (a/2)| + |log a|
  have hl : 0 ≤ L := by unfold L; positivity
  let R := V*(a*L+1)
  have hr : 0 < R := by unfold R; positivity
  let C := P+D+(|b|+1)*√a+H*√a+√R
  have hc : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hc,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop a),
    ht.eventually (eventually_ge_atTop (2/a)),eventually_gt_atTop 1] with n h1 h2 hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn'
  have hx := (div_le_iff₀ ha).mp h2
  let w := ⌊a*√n⌋₊
  have hw : (w:ℝ) ≤ a*√n := Nat.floor_le (by positivity)
  have hw' : a*√n ≤ (w:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hw1 : 1 ≤ (w:ℝ) := by linarith
  have hw0 := zero_lt_one.trans_le hw1
  have hwn : w ≤ n := Nat.cast_le (α := ℝ) |>.mp (hw.trans
    ((mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)).trans_eq (mul_self_sqrt hn0.le)))
  refine ⟨w,hwn,hw,hw',?_⟩
  intro m k hm hk
  let q := (n:ℝ)^(1/4:ℝ)
  have hq : √(√n) = q := by
    unfold q
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul hn0.le]; norm_num
  have hq1 : 1 ≤ q := Real.one_le_rpow hn'.le (by norm_num)
  have hroot : √w ≤ √a*q := by rw [← hq,← sqrt_mul ha.le]; exact sqrt_le_sqrt hw
  have hlw := log_nonneg hw1
  have hlw' := log_le_sub_one_of_pos (sqrt_pos.mpr hw0)
  rw [log_sqrt hw0.le] at hlw'
  have hlog : |log w - log n/2| ≤ L := by
    have h₁ := log_le_log hw0 hw
    have h₂ := log_le_log (show 0 < a/2*√n by positivity)
      (show a/2*√n ≤ (w:ℝ) by linarith)
    rw [log_mul (by positivity) (by positivity),log_sqrt hn0.le] at h₁ h₂
    unfold L
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log a),neg_abs_le (log (a/2)),
      abs_nonneg (log a),abs_nonneg (log (a/2))]
  have hnlog := log_pos hn'
  have hl' := log_le_sub_one_of_pos (sqrt_pos.mpr hn0)
  rw [log_sqrt hn0.le] at hl'
  have hdiff : |V*w*log w - a*V/2*√n*log n| ≤ R*√n := by
    have hwlog := mul_le_mul_of_nonneg_left hlog hw0.le
    have he := mul_le_mul_of_nonneg_right hw hl
    have hu := mul_le_mul_of_nonneg_right hw hnlog.le
    have hu' := mul_le_mul_of_nonneg_right hw' hnlog.le
    rw [← abs_of_nonneg hw0.le,← abs_mul,abs_of_nonneg hw0.le] at hwlog
    unfold R
    have hsub : |(w:ℝ)*log w - a/2*√n*log n| ≤ (a*L+1)*√n := by
      rw [abs_le] at hwlog ⊢
      constructor <;> linarith only [hwlog,he,hu,hu',hl',sqrt_nonneg (n:ℝ)]
    rw [show V*w*log w-a*V/2*√n*log n = V*((w:ℝ)*log w-a/2*√n*log n) by ring,
      abs_mul,abs_of_pos hv,mul_assoc V]
    exact mul_le_mul_of_nonneg_left hsub hv.le
  have hrg := rootGap (by positivity) (by positivity) hdiff
  rw [sqrt_mul (show 0 ≤ a*V/2*√n by positivity),sqrt_mul (show 0 ≤ a*V/2 by positivity),
    sqrt_mul hr.le,hq,mul_assoc (√(a*V/2))] at hrg
  have hmp : |m-a*D*√n| ≤ (P+D+(|b|+1)*√a)*q := by
    have hb := abs_le.mp (show |b*√w| ≤ |b| * √w by rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)])
    change |m - (D*w + b*√w + (if 0 < U then (1:ℝ)/2 else 0)*log w)| ≤ P at hm
    split at hm <;> rw [abs_le] at hm ⊢ <;> constructor <;>
      linarith only [hm,hb,hlw,hlw',hroot,mul_le_mul_of_nonneg_left hroot (abs_nonneg b),
        mul_le_mul_of_nonneg_left hq1 hp.le,mul_le_mul_of_nonneg_left hq1 hd.le,
        mul_le_mul_of_nonneg_left hw hd.le,mul_le_mul_of_nonneg_left hw' hd.le,sqrt_nonneg (w:ℝ)]
  constructor
  · refine hmp.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hq1))
    unfold C
    linarith only [mul_pos hh (sqrt_pos.mpr ha),sqrt_nonneg R]
  refine (abs_sub_le _ (√(V*w*log w)) _).trans ((add_le_add hk hrg).trans ?_)
  have h0 : 0 ≤ (P+D+(|b|+1)*√a)*q := by have := zero_le_one.trans hq1; positivity
  change H*√w+√R*q ≤ C*q
  unfold C
  linarith only [h0,mul_le_mul_of_nonneg_left hroot hh.le]

end
open Lean in
run_cmd do
  for decl in [``klBook_round] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
