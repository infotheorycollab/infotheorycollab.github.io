module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Schedule
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Adaptive

open Real Finset Cuts
open scoped Classical
variable {q n r : ℕ}

def ceiling (q : ℕ) := (1/(4*exp 1))*√q*log q/log (log q)

structure Range (q n : ℕ) : Prop extends Large (√q) (log q) (log (log q)) where
  qbig : 1 < (q:ℝ)
  nbig : 2 ≤ n
  upper : (n:ℝ) ≤ ceiling q

theorem Range.limit (h : Range q n) :
    4*exp 1*n*log (log q) ≤ √q*log q := by
  have hl : 0 < log (log q) := by linarith [h.big]
  have hh := (le_div_iff₀ hl).mp h.upper
  field_simp at hh
  linarith

theorem Range.len (h : Range q n) : (n:ℝ) ≤ √q*log q := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h.nbig
  exact h.toLarge.length (by linarith) h.limit

theorem Range.slack (h : Range q n) : 512*(n:ℝ) ≤ q := by
  linarith [h.len,mul_le_mul_of_nonneg_right h.powers.2.2 (Real.sqrt_nonneg q),
    Real.sq_sqrt (Nat.cast_nonneg q)]

theorem Range.small (h : Range q n) : n ≤ q := by
  have : 512*n ≤ q := by exact_mod_cast h.slack
  omega

theorem Range.window (h : Range q n) (hr : r ≤ n/2) (ht : √q ≤ 16*(r:ℝ)) :
    ∃ t : ℕ, 2*t+r < q ∧ Window (√q) (log q) (log (log q)) n r t := by
  let a := 2*(r:ℝ)*(log (log q)-2)/log q
  let t := ⌈a⌉₊
  have hh : 0 < log q := by linarith [h.lower.1]
  have ha : 0 ≤ a := div_nonneg
    (mul_nonneg (by positivity) (by linarith [h.big])) hh.le
  have hw : Window (√q) (log q) (log (log q)) n r t :=
    ⟨h.toLarge,h.limit,by exact_mod_cast (show 2*r ≤ n by omega),ht,
      (div_le_iff₀ hh).mp (Nat.le_ceil a),by
        have hu : (t:ℝ)-1 ≤ a := by unfold t; linarith [Nat.ceil_lt_add_one ha]
        linarith [(le_div_iff₀ hh).mp hu]⟩
  refine ⟨t,?_,hw⟩
  have hd := hw.denominator.1
  rw [sq_sqrt (Nat.cast_nonneg q)] at hd
  have hq : (1024:ℝ) ≤ q := by linarith [h.lower.1,log_le_sub_one_of_pos (by linarith [h.qbig] : 0 < (q:ℝ))]
  exact_mod_cast (show 2*(t:ℝ)+r < q by linarith)

theorem Range.good_base (h : Range q n) {D m Q : ℝ}
    (_hd : 0 ≤ D) (hg : D ≤ q/16) (hd' : D ≤ n*√q)
    (hm : m ≤ n) (hp : (q:ℝ)-n ≤ Q) :
    let b := D / Q + √(m / Q)
    b ≤ 1/8 ∧ ((n:ℝ) ≤ log q → b ≤ 1/log q) := by
  intro b
  have hq : 0 < (q:ℝ) := by linarith [h.qbig]
  have hs : 0 < √q := by positivity
  have hh : 0 < log q := by linarith [h.lower.1]
  have hl := h.slack
  have hQ : 0 < Q := by linarith
  have root (x : ℝ) (hx : 0 < x) (he : m ≤ x^2 * Q) : √(m/Q) ≤ x :=
    (sqrt_le_iff.mpr ⟨hx.le,(div_le_iff₀ hQ).mpr he⟩)
  constructor
  · unfold b
    linarith [root (1/20) (by norm_num) (by linarith),
      (div_le_iff₀ hQ).mpr (by linarith : D ≤ 3/40 * Q)]
  intro hn
  have h1 := mul_le_mul_of_nonneg_left hd' hh.le
  have h2 := mul_le_mul_of_nonneg_right hn (mul_nonneg hs.le hh.le)
  have h3 := mul_le_mul_of_nonneg_right h.powers.1 hs.le
  have h4 := sq_sqrt hq.le
  have hdq : D/Q ≤ 1/(2*log q) := by
    rw [div_le_div_iff₀ hQ (by positivity)]
    linarith
  have h5 : m ≤ (1/(2*log q))^2 * Q := by
    field_simp
    have h6 := mul_le_mul_of_nonneg_right (hm.trans hn) (sq_nonneg (log q))
    have h7 : √q ≤ q := by nlinarith [h.lower.2.2.1]
    linarith [h.powers.2.1]
  unfold b
  apply le_trans (add_le_add hdq (root _ (by positivity) h5))
  field_simp
  linarith

theorem Range.good_power (h : Range q n) (hr : r ≤ n/2)
    {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1/8) (hs : (n:ℝ) ≤ log q → b ≤ 1/log q) :
    b^(n-r) ≤ (2/√(log q))/2^n := by
  have hh : 0 < log q := by linarith [h.lower.1]
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,sq_sqrt hh.le,← pow_mul,← pow_mul,mul_comm n 2,pow_mul (2:ℝ)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hb (by linarith) (by omega : n ≤ (n-r)*2)) (by positivity : 0 ≤ ((2:ℝ)^2)^n)).trans ?_
  rw [← mul_pow]
  by_cases hn : (n:ℝ) ≤ log q
  · have hl : b*2^2 ≤ 2^2/log q := by
      exact (mul_le_mul_of_nonneg_right (hs hn) (by positivity : 0 ≤ (2:ℝ)^2)).trans_eq (by ring)
    exact le_trans (by simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ b*2^2) (by linarith) (by have := h.nbig; omega : 1 ≤ n)) hl
  refine (pow_le_pow_left₀ (by positivity) (show b*2^2 ≤ 1/2 by linarith) _).trans ?_
  rw [div_pow,one_pow]
  exact div_le_div₀ (by positivity) (by norm_num) hh
    (by linarith [show (n:ℝ) < 2^n by exact_mod_cast Nat.lt_two_pow_self (n := n)])

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

/-- Distinct-root Weil input, in the weaker form r√q for r nonzero. -/
def DistinctWeil (K : Type*) [Field K] [DecidableEq K] [Fintype K] : Prop :=
  ∀ A : Finset K, A.Nonempty → |discrepancySum A| ≤ A.card*√(Fintype.card K)

def bad (A : Finset K) : ℝ := if (1/16:ℝ)*Fintype.card K < |discrepancySum A| then 1 else 0

theorem bad_sum (h : Range (Fintype.card K) n) (hw : DistinctWeil K) (ht : TupleWeil K)
    (hr : 1 ≤ r) (hr' : r ≤ n/2) :
    (n.choose r:ℝ)*avg (univ.powersetCard r : Finset (Finset K)) bad ≤ 2/(Fintype.card K:ℝ)^2 := by
  by_cases hl : √(Fintype.card K) ≤ 16*(r:ℝ)
  · obtain ⟨t,hq,w⟩ := h.window hr' hl
    rw [← tuple_avg (by have := h.small; omega : r ≤ Fintype.card K)]
    exact (mul_le_mul_of_nonneg_left (tail ht hr hq (by norm_num : 0 < (1/16:ℝ))) (by positivity)).trans
      (weighted h.qbig w)
  have hz (A) (ha : A ∈ (univ.powersetCard r : Finset (Finset K))) : bad A = 0 := by
    have hc := (mem_powersetCard.mp ha).2
    have he := hw A (card_pos.mp (by omega))
    rw [hc] at he
    unfold bad
    apply ite_eq_right
    linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hl) (Real.sqrt_nonneg (Fintype.card K)),
      sq_sqrt (Nat.cast_nonneg (Fintype.card K))]
  unfold avg
  rw [sum_eq_zero hz,zero_div,mul_zero]
  positivity


theorem good_cost (h : Range (Fintype.card K) n) (hw : DistinctWeil K)
    (hr : 1 ≤ r) (hr' : r ≤ n/2) :
    cost K n r ≤ (2/√(log (Fintype.card K)))/2^n +
      avg (univ.powersetCard r : Finset (Finset K)) bad := by
  let B := (2/√(log (Fintype.card K)))/2^n
  let P : Finset (Finset K) := univ.powersetCard r
  have hp : 0 < (P.card:ℝ) := by
    unfold P
    rw [card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_pos (show r ≤ Fintype.card K by have := h.small; omega)
  have he (A : Finset K) (hA : A ∈ P) :
      |sample (univ \ A) (population A) (n-r)| ≤ B + bad A := by
    have hc := (mem_powersetCard.mp hA).2
    have hs (y) (hy : y ∈ univ \ A) : population A y ^ 2 = 1 := by
      unfold population
      rw [← prod_pow]
      exact prod_eq_one fun x hx => chi_sq (sub_ne_zero.mpr (by
        rintro rfl; exact (mem_sdiff.mp hy).2 hx))
    unfold bad
    split
    · exact (sample_unit hs _).trans (le_add_of_nonneg_left (by unfold B; positivity))
    rename_i hg
    rw [add_zero]
    have hu : (univ \ A).card = Fintype.card K-r := by
      rw [card_sdiff_of_subset (subset_univ A),card_univ,hc]
    have hn := h.nbig
    have hq := h.small
    have he := (sample_bound hs (by omega : 1 ≤ n-r) (by omega)).trans (min_le_right _ _)
    rw [population_sum,hu,Nat.cast_sub (by omega : r ≤ Fintype.card K),
      Nat.cast_sub (by omega : r ≤ n)] at he
    have hd := hw A (card_pos.mp (by omega))
    rw [hc] at hd
    have hrn : (r:ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
    have hh := h.good_base (abs_nonneg (discrepancySum A)) (by linarith)
      (hd.trans (mul_le_mul_of_nonneg_right hrn (by positivity))) (m := (n:ℝ)-r-1)
      (Q := (Fintype.card K:ℝ)-r-(n-r)+1) (by linarith) (by linarith)
    have hQ : 0 < (Fintype.card K:ℝ)-r-(n-r)+1 := by
      linarith [show (n:ℝ) ≤ Fintype.card K by exact_mod_cast hq]
    simp_rw [← population_eval] at he
    exact he.trans (h.good_power hr' (by positivity) hh.1 hh.2)
  unfold cost avg
  refine (div_le_div_of_nonneg_right (sum_le_sum he) hp.le).trans (le_of_eq ?_)
  rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem finite_error (h : Range (Fintype.card K) n) (hw : DistinctWeil K) (ht : TupleWeil K)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hs : ∏ i, ε i = tau K ^ n.choose 2) :
    |(2:ℝ)^(n-1) * probability K ε - 1| ≤
      2/√(log (Fintype.card K)) + 2/Fintype.card K := by
  let q := Fintype.card K
  let B := (2/√(log q))/2^n
  let I := Icc 1 (n/2)
  have h1 (r : ℕ) (hr : r ∈ I) : (n.choose r:ℝ) * cost K n r ≤
      (n.choose r:ℝ)*B + 2/(q:ℝ)^2 := by
    obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
    refine (mul_le_mul_of_nonneg_left (good_cost h hw hr hr') (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (bad_sum h hw ht hr hr')
  refine (Cuts.cut_bound h.nbig h.small hε hs).trans ((sum_le_sum h1).trans ?_)
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  apply add_le_add
  · have hu : I ⊆ range (n+1) := fun i hi => mem_range.mpr (by have := mem_Icc.mp hi; omega)
    have he : ∑ r ∈ I, (n.choose r:ℝ) ≤ 2^n := by
      exact_mod_cast ((sum_le_sum_of_subset hu (f := n.choose)).trans_eq (Nat.sum_range_choose n))
    refine (mul_le_mul_of_nonneg_right he (by unfold B; positivity : 0 ≤ B)).trans (le_of_eq ?_)
    exact mul_div_cancel₀ _ (by positivity)
  have hm : (I.card:ℝ) ≤ q := by
    exact_mod_cast (show I.card ≤ q by unfold I q; rw [Nat.card_Icc]; have := h.small; omega)
  have hq : 0 < (q:ℝ) := by unfold q; exact_mod_cast Fintype.card_pos
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2/(q:ℝ)^2)).trans (le_of_eq ?_)
  change (q:ℝ)*_ = 2/q
  field_simp

/-- A single real threshold works simultaneously over all fields, all
lengths up to the stated ceiling and all admissible sign vectors. -/
theorem uniform_error {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℝ, ∀ q : ℕ, Q ≤ q → ∀ n : ℕ, 2 ≤ n → (n:ℝ) ≤ ceiling q →
      Range q n ∧ 2/√(log q) + 2/q < η := by
  let H := exp 10000000 + (8/η)^2 + 8/η
  refine ⟨exp H,?_⟩
  intro q hq n hn hupper
  have hh : 0 < H := by unfold H; positivity
  have hp : 1 < (q:ℝ) := (Real.one_lt_exp_iff.mpr hh).trans_le hq
  have hl : H ≤ log q := (le_log_iff_exp_le (by linarith : 0 < (q:ℝ))).mpr hq
  unfold H at hl
  have hx : exp 10000000 ≤ log q := by linarith [sq_nonneg (8/η),show 0 < 8/η by positivity]
  refine ⟨⟨large_of_log _ hp ((le_log_iff_exp_le (log_pos hp)).mpr hx),hp,hn,hupper⟩,?_⟩
  have hu : 8/η ≤ √(log q) := Real.le_sqrt_of_sq_le (by
    linarith [Real.exp_pos 10000000,show 0 < 8/η by positivity])
  have hv : 8/η ≤ q := by linarith [Real.exp_pos 10000000,sq_nonneg (8/η),log_le_sub_one_of_pos (show 0 < (q:ℝ) by linarith)]
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) hu
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) hv
  rw [div_div_eq_mul_div] at h1 h2
  linarith

theorem prescribed {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℝ, ∀ (K : Type*) [Field K] [DecidableEq K] [Fintype K],
      DistinctWeil K → TupleWeil K → Q ≤ Fintype.card K →
      ∀ n : ℕ, 2 ≤ n → (n:ℝ) ≤ ceiling (Fintype.card K) →
      ∀ ε : Fin n → ℝ, (∀ i, ε i ^ 2 = 1) → (∏ i, ε i) = tau K ^ n.choose 2 →
      |(2:ℝ)^(n-1) * probability K ε - 1| < η := by
  obtain ⟨Q,hQ⟩ := uniform_error hη
  refine ⟨Q,?_⟩
  intro K _ _ _ hw ht hq n hn hu ε hε hs
  obtain ⟨h,he⟩ := hQ _ hq n hn hu
  exact (finite_error h hw ht ε hε hs).trans_lt he

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Adaptive
