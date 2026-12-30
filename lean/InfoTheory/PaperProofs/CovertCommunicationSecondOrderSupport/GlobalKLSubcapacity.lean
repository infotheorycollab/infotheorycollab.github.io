import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.GlobalKLLimit

/-! Theorem 3(3). The subcapacity converse follows already from a positive
first-order throughput limit. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem globalKL_subcapacity (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 ≤ δ)
    {L : ℝ} (hL : 0 < L) (M K : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => log (M n)/√n) atTop (𝓝 L))
    (hcode : ∀ᶠ n in atTop, fixedKeyMeasure B W ε n
      (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) (M n) (K n)) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    (√(L*binaryVariance W/(2*D)) : EReal) ≤ liminf
      (fun n => ((log (K n) / ((n:ℝ)^(1/4:ℝ)*√(log n)) : ℝ) : EReal)) atTop := by
  intro D
  let V := binaryVariance W
  let S := √(L*V/(2*D))
  have hd : 0 < D := hD
  have hv' : 0 < V := hv
  have hs : 0 < S := by unfold S; positivity
  have hlog : Tendsto (fun n => log (M n)) atTop atTop := by
    have ht := hm.pos_mul_atTop hL (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have ht : Tendsto M atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mp
      (tendsto_atTop_mono (fun n => log_le_self (Nat.cast_nonneg (M n))) hlog)
  have hl : Tendsto (fun n : ℕ => log (log (M n))/log n) atTop (𝓝 (1/2)) := by
    have hh : Tendsto (fun n : ℕ => log (log (M n)/√n)/log n) atTop (𝓝 0) :=
      (hm.log hL.ne').div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h := hh.add_const (1/2)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1,hlog.eventually (eventually_gt_atTop 0)] with n hn hp
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    rw [log_div hp.ne' (by positivity),log_sqrt (Nat.cast_nonneg _)]
    field_simp [(log_pos hn').ne']
    <;> ring
  let F := fun n : ℕ => √(V/D * log (M n) * log (log (M n)))
  let G := fun n : ℕ => (n:ℝ)^(1/4:ℝ)*√(log n)
  have hratio : Tendsto (fun n => F n / G n) atTop (𝓝 S) := by
    have hh := ((hm.const_mul (V/D)).mul hl).sqrt
    rw [show V/D * L * (1/2) = L*V/(2*D) by ring] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 1,hlog.eventually (eventually_gt_atTop 1)] with n hn hp
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hp' := zero_lt_one.trans hp
    have hq : √(√n) = (n:ℝ)^(1/4:ℝ) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hn0 := log_pos hp
    unfold F G
    rw [← hq,← sqrt_mul (sqrt_nonneg _),← sqrt_div (by positivity)]
    congr 1
    ring
  apply keyScale_liminf hs
  intro c hc hc'
  obtain ⟨d,hd',hd1⟩ := exists_between ((div_lt_one hs).mpr hc')
  have hd0 := (div_pos hc hs).trans hd'
  have hmin := hratio.const_mul d
  filter_upwards [ht.eventually (globalKL_bound B W hb hw hD he hv hε hε' hδ hd0 hd1),hcode,
    hmin.eventually (lt_mem_nhds ((div_lt_iff₀ hs).mp hd')),eventually_gt_atTop 1] with n hn hf hr hp
  have hp' : (1:ℝ) < n := by exact_mod_cast hp
  have hG : 0 < G n := by have := log_pos hp'; unfold G; positivity
  rw [← mul_div_assoc] at hr
  exact hr.le.trans (div_le_div_of_nonneg_right (hn n _ hf).le hG.le)

end
open Lean in
run_cmd do
  for decl in [``globalKL_subcapacity] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
