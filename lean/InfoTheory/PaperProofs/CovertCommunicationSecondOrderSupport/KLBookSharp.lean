import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookRound
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.GlobalKLSubcapacity

/-! Theorem 3(3). Subcapacity sharpness for the actual operational key and
message counts. Both attainability remainders are O(n^(1/4)). -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

private theorem keyScale_error {K : ℕ → ℕ} {C L : ℝ} {f g : ℕ → ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n)
    (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ n : ℕ in atTop, |log (K n)-L*(f n*g n)| ≤ C*f n) :
    Tendsto (fun n => log (K n)/(f n*g n)) atTop (𝓝 L) := by
  have ht : Tendsto (fun n => C/g n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  filter_upwards [hf,h,hg.eventually (eventually_gt_atTop 0),ht.eventually (gt_mem_nhds hη)]
    with n hp hn hq he
  have hfg := mul_pos hp hq
  rw [Real.dist_eq,div_sub' hfg.ne',mul_comm _ L,abs_div,abs_of_pos hfg]
  exact (div_le_div_of_nonneg_right hn hfg.le).trans_lt
    (by rw [mul_comm C,mul_div_mul_left _ _ hp.ne']; exact he)

theorem globalKL_sharp (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ)
    (hne : dmcRow W true ≠ dmcRow W false)
    {L : ℝ} (hL : 0 < L)
    (hL' : L < √(2*δ) / √(chiSqDivergence (dmcRow W true) (dmcRow W false)) *
      klNats (dmcRow B true) (dmcRow B false)) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance W
    let c := √(L*V/(2*D))
    let q := fun n : ℕ => (n:ℝ)^(1/4:ℝ)
    let s := fun n => q n * √(log n)
    let ok := fun n m k => fixedKeyMeasure B W ε n
      (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) m k
    (∀ M K : ℕ → ℕ, (∀ᶠ n in atTop, ok n (M n) (K n)) →
      (∃ C > 0, ∀ᶠ n in atTop, |log (M n)-L*√n| ≤ C*q n) →
      (c : EReal) ≤ liminf (fun n => ((log (K n)/s n : ℝ) : EReal)) atTop) ∧
    ∃ M K : ℕ → ℕ, Tendsto (fun n => log (K n)/s n) atTop (𝓝 c) ∧
      ∃ C > 0, ∀ᶠ n in atTop, ok n (M n) (K n) ∧
        |log (M n)-L*√n| ≤ C*q n ∧ |log (K n)-c*s n| ≤ C*q n := by
  intro D V c q s ok
  have hd : 0 < D := hD
  have hq : ∀ᶠ n in atTop, 0 < q n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold q
    positivity
  constructor
  · rintro M K hcode ⟨C,_,h⟩
    apply globalKL_subcapacity B W hb hw hD he hv hε hε' hδ.le hL M K _ hcode
    have heq (n : ℕ) : √n = q n * q n := by
      unfold q
      by_cases h : n = 0
      · subst n; norm_num
      rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)),show (1/4:ℝ)+1/4 = 1/2 by norm_num,
        sqrt_eq_rpow]
    have ht : Tendsto q atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
    simp_rw [heq] at h ⊢
    exact keyScale_error hq ht h
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  have hχ : 0 < χ := chi_pos_of_ne _ _ hw hne
  let a := L/D
  have ha : 0 < a := div_pos hL hd
  have hs : a^2*χ/2 < δ := by
    have h1 : a < √(2*δ)/√χ := (div_lt_iff₀ hd).mpr hL'
    have h2 := pow_lt_pow_left₀ ((lt_div_iff₀ (sqrt_pos.mpr hχ)).mp h1)
      (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,sq_sqrt hχ.le,sq_sqrt (by positivity)] at h2
    linarith
  obtain ⟨P,hP,H,hH,hc⟩ := klBook_interior B W hb hw hD he hv hε hε' ha hχ hs
  obtain ⟨C,hC,hr⟩ := klBook_round ha hd hv hP hH (binaryVariance B) ε
  have hseq : ∀ᶠ n in atTop, ∃ M K : ℕ, ok n M K ∧
      |log M-L*√n| ≤ C*q n ∧ |log K-c*s n| ≤ C*q n := by
    filter_upwards [hc,hr] with n hn hi
    obtain ⟨w,hwn,hwa,hgap,hu⟩ := hi
    obtain ⟨M,K,hm,hk,hcode⟩ := hn w hwn hwa hgap
    have hh := hu _ _ hm hk
    rw [show a*D = L from div_mul_cancel₀ _ hd.ne',
      show a * binaryVariance W / 2 = L*V/(2*D) by unfold a V; ring] at hh
    exact ⟨M,K,hcode,hh⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hseq
  choose! M K hMK using hN
  have hh : ∀ᶠ n in atTop, ok n (M n) (K n) ∧
      |log (M n)-L*√n| ≤ C*q n ∧ |log (K n)-c*s n| ≤ C*q n :=
    (eventually_ge_atTop N).mono hMK
  refine ⟨M,K,?_,C,hC,hh⟩
  exact keyScale_error hq
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    (hh.mono fun _ h => h.2.2)

end
open Lean in
run_cmd do
  for decl in [``globalKL_sharp] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
