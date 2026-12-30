import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.GlobalKLBound

/-! Theorem 3(3). The normalized global liminf in the extended reals,
and a single uniform bound on all message counts at bounded key size. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem keyScale_liminf {r : ℝ} (hr : 0 < r) {f : ℕ → ℝ}
    (h : ∀ c : ℝ, 0 < c → c < r → ∀ᶠ n in atTop, c ≤ f n) :
    (r : EReal) ≤ liminf (fun n => (f n : EReal)) atTop := by
  by_contra! he
  obtain ⟨x,hx,hx'⟩ := EReal.exists_between_coe_real he
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hr (EReal.coe_lt_coe_iff.mp hx'))
  have hl : (c : EReal) ≤ liminf (fun n => (f n : EReal)) atTop :=
    le_liminf_of_le (h := (h c (max_lt_iff.mp hc).1 hc').mono
      fun n hn => EReal.coe_le_coe hn)
  exact (hx.trans (EReal.coe_lt_coe (max_lt_iff.mp hc).2)).not_ge hl

theorem globalKL_limit (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 ≤ δ)
    (M K : ℕ → ℕ) (hm : Tendsto M atTop atTop)
    (hcode : ∀ᶠ n in atTop, fixedKeyMeasure B W ε n
      (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) (M n) (K n)) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    (1 : EReal) ≤ liminf (fun n => ((log (K n) /
      √(binaryVariance W/D * log (M n) * log (log (M n))) : ℝ) : EReal)) atTop := by
  intro D
  rw [← EReal.coe_one]
  apply keyScale_liminf zero_lt_one
  intro c hc hc'
  have ht : Tendsto (fun n => log (M n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [hm.eventually (globalKL_bound B W hb hw hD he hv hε hε' hδ hc hc'),
    hcode,ht.eventually (eventually_gt_atTop 1)] with n hn hco hp
  have hd : 0 < D := hD
  have hp' := zero_lt_one.trans hp
  have hl := log_pos hp
  exact (le_div_iff₀ (by positivity)).mpr (hn n _ hco).le

theorem globalKL_bounded (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 ≤ δ)
    (J : ℕ) :
    ∃ N : ℕ, ∀ n M K : ℕ, K ≤ J → fixedKeyMeasure B W ε n
      (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) M K → M ≤ N := by
  let D := klNats (dmcRow B true) (dmcRow B false)
  have hd : 0 < D := hD
  have ht : Tendsto (fun M : ℕ => log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun M : ℕ => (1/2:ℝ)*√(binaryVariance W/D*log M*log (log M)))
      atTop atTop := (Real.tendsto_sqrt_atTop.comp
        ((ht.const_mul_atTop (div_pos hv hd)).atTop_mul_atTop₀
          (Real.tendsto_log_atTop.comp ht))).const_mul_atTop (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((globalKL_bound B W hb hw hD he hv hε hε' hδ
      (by norm_num : (0:ℝ)<1/2) (by norm_num)).and (hl.eventually (eventually_ge_atTop (log J))))
  refine ⟨N,?_⟩
  intro n M K hK hcode
  by_contra! h
  obtain ⟨hu,hh⟩ := hN M h.le
  have hk : 0 < K := by obtain ⟨_,hk,_⟩ := hcode; exact hk
  exact (hu n K hcode).not_ge ((log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hK)).trans hh)

end
open Lean in
run_cmd do
  for decl in [``keyScale_liminf,``globalKL_limit,
      ``globalKL_bounded] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
