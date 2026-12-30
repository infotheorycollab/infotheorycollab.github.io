import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InfiniteState

/-! Strict average-power slack in the scalar achievability argument. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private def scaledMoment (Q s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let k := Real.sqrt Q + s * (p.2 - Real.sqrt Q)
  (s ^ 2 * residual p + k ^ 2, k)

private theorem scaledMoment_cost {Q : ℝ} (hQ : 0 ≤ Q) (p : ℝ × ℝ) (s : ℝ) :
    (scaledMoment Q s p).1 + Q - 2 * (scaledMoment Q s p).2 * Real.sqrt Q =
      s ^ 2 * (p.1 + Q - 2 * p.2 * Real.sqrt Q) := by
  dsimp [scaledMoment, residual]
  linear_combination s^2 * Real.sq_sqrt hQ - Real.sq_sqrt hQ

private theorem scaledMoment_feasible {P Q : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q)
    {p : ℝ × ℝ} (hp : p ∈ feasible P Q) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    scaledMoment Q s p ∈ feasible P Q ∧
      (scaledMoment Q s p).1 + Q - 2 * (scaledMoment Q s p).2 * Real.sqrt Q < P := by
  have hr := residual_nonneg hp
  have hs₂ : s ^ 2 < 1 := by nlinarith [mul_pos hs₀ (sub_pos.mpr hs₁)]
  have hpc : p.1 + Q - 2 * p.2 * Real.sqrt Q ≤ P := hp.2.2.2
  let q := scaledMoment Q s p
  have hk : q.2 = s * p.2 + (1-s) * Real.sqrt Q := by dsimp [q, scaledMoment]; ring
  have hk₀ : 0 ≤ q.2 := by
    rw [hk]
    exact add_nonneg (mul_nonneg hs₀.le hp.2.1)
      (mul_nonneg (sub_nonneg.mpr hs₁.le) (Real.sqrt_nonneg _))
  have hkv : q.2 ^ 2 ≤ q.1 := le_add_of_nonneg_left (mul_nonneg (sq_nonneg s) hr)
  have hv₀ : 0 ≤ q.1 := (sq_nonneg _).trans hkv
  have hqP : q.1 + Q - 2 * q.2 * Real.sqrt Q < P := by
    change (scaledMoment Q s p).1 + Q - 2 * (scaledMoment Q s p).2 * Real.sqrt Q < P
    rw [scaledMoment_cost hQ]
    exact (mul_le_mul_of_nonneg_left hpc (sq_nonneg s)).trans_lt
      ((mul_lt_mul_of_pos_right hs₂ hP).trans_eq (one_mul P))
  have hks : q.2 ≤ Real.sqrt q.1 := by
    rw [← Real.sq_sqrt hv₀] at hkv
    exact le_of_sq_le_sq hkv (Real.sqrt_nonneg _)
  exact ⟨⟨hv₀, hk₀, hks, hqP.le⟩, hqP⟩

/-- A feasible positive-residual profile above a target rate can be
perturbed to maintain that gap with strictly less power. -/
theorem exists_strict_power_profile {P Q A B R : ℝ}
    (hP : 0 < P) (hQ : 0 ≤ Q) (hA : 0 < A) (hAB : A < B)
    {p : ℝ × ℝ} (hp : p ∈ feasible P Q)
    (hr : 0 < residual p) (hR : R < phi A B p) :
    ∃ q ∈ feasible P Q,
      q.1 + Q - 2 * q.2 * Real.sqrt Q < P ∧ 0 < residual q ∧ R < phi A B q := by
  let s (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hs₀ (n : ℕ) : 0 < s n := by
    change 0 < 1 - 1 / ((n : ℝ) + 2)
    apply sub_pos.mpr ((div_lt_one (by positivity)).mpr ?_)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs₁ (n : ℕ) : s n < 1 := sub_lt_self _ (by positivity)
  have hs : Tendsto s atTop (𝓝 1) := by
    have h := tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop
    have hd : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  have hcont : Continuous (fun a => scaledMoment Q a p) := by unfold scaledMoment; fun_prop
  have hp' : scaledMoment Q 1 p = p := by
    obtain ⟨v, k⟩ := p
    dsimp [scaledMoment, residual]
    congr <;> ring
  have hq : Tendsto (fun n => scaledMoment Q (s n) p) atTop (𝓝 p) := by
    simpa only [Function.comp_def, hp'] using hcont.continuousAt.tendsto.comp hs
  have hmem (n : ℕ) := scaledMoment_feasible hP hQ hp (hs₀ n) (hs₁ n)
  have hwithin : Tendsto (fun n => scaledMoment Q (s n) p) atTop
      (𝓝[feasible P Q] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall fun n => (hmem n).1⟩
  have hf := ((continuousOn_phi hA hAB) p hp).tendsto.comp hwithin
  obtain ⟨n, hn⟩ := (hf.eventually (Ioi_mem_nhds hR)).exists
  refine ⟨_, (hmem n).1, (hmem n).2, ?_, hn⟩
  have he : residual (scaledMoment Q (s n) p) = (s n) ^ 2 * residual p := by
    simp only [residual, scaledMoment]
    ring
  rw [he]
  exact mul_pos (sq_pos_of_pos (hs₀ n)) hr

private theorem phi_eq_zero_of_zero_residual {P Q A B : ℝ} (hB : 0 < B)
    {p : ℝ × ℝ} (hp : p ∈ feasible P Q) (hzero : residual p = 0) : phi A B p = 0 := by
  let w := tradeoff B p
  have hv : 0 ≤ p.1 := hp.1
  have hk : 0 ≤ p.2 := hp.2.1
  have hsq : p.1 = p.2 ^ 2 := sub_eq_zero.mp hzero
  have hsqrt := hp.2.2.1.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right hB.le))
  have hw : 0 ≤ w := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt hk
    unfold w tradeoff
    nlinarith only [hsq, hmul]
  have he : p.1 * (B - 2*w) - w^2 = (p.1+B) * residual p := by
    calc
      _ = p.1*(B+p.1) - p.2^2*(Real.sqrt (p.1+B))^2 := by unfold w tradeoff; ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]; unfold residual; ring
  have hpen : penalty B p = p.1 := by
    rw [penalty, max_eq_left hw]
    apply (div_eq_iff (denominator_pos hB hp).ne').mpr
    change w^2 = p.1 * (B - 2*w)
    rw [hzero, mul_zero] at he
    linarith only [he]
  unfold phi
  split_ifs
  · rw [hpen, sub_self]
  · simp [hzero, gaussianRate]

/-- Every nonnegative rate strictly below the scalar formula has a
positive-residual Gaussian profile with strict power slack. -/
theorem exists_strict_power_below_scalarValue {P Q A B R : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hAB : A < B)
    (hR₀ : 0 ≤ R) (hR : R < scalarValue P Q A B) :
    ∃ q ∈ feasible P Q,
      q.1 + Q - 2 * q.2 * Real.sqrt Q < P ∧ 0 < residual q ∧ R < phi A B q := by
  obtain ⟨v, hv, hm, _⟩ := exists_phi_maximizer hP.le hQ hA hAB
  let p := (v, minCorrelation P Q v)
  have hp : p ∈ feasible P Q := minCorrelation_feasible hP.le hQ hv
  have hmax : scalarValue P Q A B = phi A B p := by
    refine IsGreatest.csSup_eq ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hm hy
  rw [hmax] at hR
  have hr : 0 < residual p := by
    rcases (residual_nonneg hp).eq_or_lt with hn | hn
    · rw [phi_eq_zero_of_zero_residual (hA.trans hAB) hp hn.symm] at hR
      exact (hR₀.not_gt hR).elim
    · exact hn
  exact exists_strict_power_profile hP hQ.le hA hAB hp hr hR

/-- Strict choices of communication, binning and threshold rates. -/
theorem exists_binning_rates {R IState IEve IBob : ℝ}
    (h : R < IBob - max IState IEve) :
    ∃ R' J τ : ℝ, R < R' ∧ max IState IEve < J ∧ R' + J < τ ∧ τ < IBob := by
  let d := (IBob - max IState IEve - R) / 4
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by norm_num)
  refine ⟨R+d, max IState IEve+d, IBob-d, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [d] at hd ⊢ <;> linarith only [hd]

end

open Lean in
run_cmd do
  for decl in #[``exists_strict_power_profile, ``exists_strict_power_below_scalarValue,
      ``exists_binning_rates] do
    let extra := (← Lean.collectAxioms decl).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
