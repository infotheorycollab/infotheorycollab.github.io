import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RawModulus

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {T u : ℝ}

noncomputable def lag (p : Path) (u : ℝ) (j : ℕ) :=
  ⌊u^5*runLength (1-p.q j) (p.ρ j)⌋₊ + 1

noncomputable def duration (p : Path) (T : ℝ) (j : ℕ) := (sites p T j:ℝ)*p.q j

theorem tuning (p : Path) (hT : 2 ≤ T) (hu : 0 < u) (h : u^2 ≤ 1/2) :
    ∀ᶠ j in atTop,
      0 < duration p T j ∧
      (lag p u j:ℝ) ≤ 2*u^5*runLength (1-p.q j) (p.ρ j) ∧
      (lag p u j:ℝ) ≤ u^2 * duration p T j ∧
      0 < (T+1)*w p j ∧ duration p T j * (1-p.q j) ≤ ((T+1)*w p j)^2 ∧
      2+(T+1)*w p j ≤ u^2 * (lag p u j:ℝ) := by
  have hT' : 0 < T := by linarith
  have hs := scales_tendsto (d := fun j => 1-p.q j) (ρ := p.ρ)
    (by
      filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj hr
      exact ⟨sub_pos.mpr hj.2,sub_lt_self _ hj.1,hr⟩)
    (p.bias.mono_right nhdsWithin_le_nhds) p.regime

  filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin,
    hs.1.eventually (gt_mem_nhds (by positivity : 0 < u^7/(T+3))),
    hs.2.2.1.eventually (eventually_ge_atTop (1/u^5)),
    (physical_scales p).1.eventually (eventually_ge_atTop 1),
    (physical_scales p).2.eventually (eventually_ge_atTop 1)] with j hq hr ht hl hw hm
  let m := runLength (1-p.q j) (p.ρ j)
  have hd := sub_pos.mpr hq.2
  have hp : 0 < p.ρ j := hr
  have hq' := hq.1
  have hm' : 0 < M p j := by linarith
  have hv : 0 < m := by unfold m runLength scale; positivity
  have hi : 1 ≤ u^5*m := (div_le_iff₀' (by positivity)).mp hl
  have hL : (lag p u j:ℝ) ≤ 2*u^5*m := by
    change ((⌊u^5*m⌋₊+1:ℕ):ℝ) ≤ _
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ u^5*m)]
  have h0 : T*M p j ≤ duration p T j := (div_le_iff₀ hq.1).mp (Nat.le_ceil _)
  have h1 : 2*M p j ≤ duration p T j :=
    (mul_le_mul_of_nonneg_right hT hm'.le).trans h0
  have h2 : duration p T j ≤ (T+1)*M p j := by
    have he := (lt_div_iff₀ hq.1).mp
      (show (sites p T j:ℝ) < (T*M p j + p.q j)/p.q j by
        rw [add_div,div_self hq'.ne']
        exact Nat.ceil_lt_add_one (by positivity))
    unfold duration
    linarith [hq.2]
  have ht' : scale (1-p.q j) (p.ρ j)*(T+3) ≤ u^7 :=
    (lt_div_iff₀ (by positivity)).mp ht |>.le
  have hu1 : u ≤ 1 := by nlinarith
  have ht1 : scale (1-p.q j) (p.ρ j) ≤ 1 := by
    by_contra! he
    nlinarith [pow_le_one₀ hu.le hu1 (n := 7)]
  have ht0 : 0 < scale (1-p.q j) (p.ρ j) := by unfold scale; positivity
  have he := scales_exact hd hp
  have h3 : m ≤ M p j := (div_le_one hm').mp
    (he.2.1.trans_le (pow_le_one₀ ht0.le ht1 (n := 2)))
  have hw2 : w p j ^ 2 = (1-p.q j)*M p j := sq_sqrt (mul_nonneg hd.le hm'.le)
  refine ⟨by linarith,hL,hL.trans ?_,by nlinarith,?_,?_⟩
  · have hu5 : u^5 ≤ u^2 := pow_le_pow_of_le_one hu.le hu1 (by decide : (2:ℕ) ≤ 5)
    linarith [mul_le_mul_of_nonneg_right hu5 hv.le,
      mul_le_mul_of_nonneg_left (h3.trans (by linarith : M p j ≤ duration p T j / 2)) (sq_nonneg u)]
  · rw [mul_pow,hw2]
    have hk := mul_le_mul_of_nonneg_left h2 hd.le
    have hb : T+1 ≤ (T+1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hb (mul_pos hd hm').le]
  have h4 : w p j = scale (1-p.q j) (p.ρ j)*m := (div_eq_iff hv.ne').mp he.1
  have h5 : u^5*m ≤ (lag p u j:ℝ) := by
    unfold lag
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h6 : w p j * (T+3) ≤ u^7*m := by
    rw [h4]
    linarith [mul_le_mul_of_nonneg_right ht' hv.le]
  linarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg u)]

run_cmd do
  for result in #[``tuning] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
