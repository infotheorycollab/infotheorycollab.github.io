import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Lean.Util.CollectAxioms

/-! Binomial leading coefficients in the weighted-template counting argument. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Asymptotics Filter Finset

/-- Removing a fixed number of reserved variables changes the leading
binomial term by at most that number times the next lower power. -/
theorem choose_fixed_offset_bound (m t k : ℕ) :
    (m+t).choose (k+1) ≤ m.choose (k+1) + t*(m+t)^k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ']
    have hp : (m+t)^k ≤ (m+t+1)^k := Nat.pow_le_pow_left (by omega) _
    have hh := (Nat.choose_le_pow (m+t) k).trans hp
    have hprev := (Nat.mul_le_mul_left t hp)
    rw [Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- The number of all degree-at-most-k monomials in the unreserved
variables has the same leading binomial term as in the full space. -/
theorem choose_sum_fixed_offset_bound (m t k : ℕ) (hm : 1 ≤ m) :
    |(∑ i ∈ range (k+2), (((m-t).choose i):ℝ)) - (m.choose (k+1):ℝ)| ≤
      (t+k+1:ℕ) * (m:ℝ)^k := by
  rw [Finset.sum_range_succ]
  have hub : (∑ i ∈ range (k+1), (m-t).choose i) ≤ (k+1)*m^k := by
    refine (Finset.sum_le_card_nsmul _ _ (m^k) fun i hi => ?_).trans_eq ?_
    · have hip : i ≤ k := by have := Finset.mem_range.1 hi; omega
      exact ((Nat.choose_le_pow (m-t) i).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)).trans
        (Nat.pow_le_pow_right hm hip)
    · simp
  have hdown : m.choose (k+1) ≤ (m-t).choose (k+1) + t*m^k := by
    let u := min m t
    have he : (m-t)+u=m := by dsimp [u]; omega
    have hu : u ≤ t := min_le_right _ _
    have hb := choose_fixed_offset_bound (m-t) u k
    rw [he] at hb
    exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)
  have hup : (m-t).choose (k+1) ≤ m.choose (k+1) := Nat.choose_le_choose _ (Nat.sub_le _ _)
  rw [← Nat.cast_sum]
  have hub' : ((∑ i ∈ range (k+1), (m-t).choose i):ℝ) ≤ (k+1:ℕ)*(m:ℝ)^k := by
    exact_mod_cast hub
  have hdown' : (m.choose (k+1):ℝ) ≤ ((m-t).choose (k+1):ℝ) + t*(m:ℝ)^k := by
    exact_mod_cast hdown
  have hup' : ((m-t).choose (k+1):ℝ) ≤ (m.choose (k+1):ℝ) := by exact_mod_cast hup
  have h0 : 0 ≤ ((∑ i ∈ range (k+1), (m-t).choose i):ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hp : 0 ≤ (m:ℝ)^k := by positivity
  have ht : 0 ≤ (t:ℝ)*m^k := by positivity
  push_cast at hub' ⊢
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Comparison of the upper encoding count and the lower count from
any fixed template bounds its effective dimension. -/
theorem leading_coefficient_le_of_bounds {f : ℕ → ℝ} {k : ℕ} {a b L U : ℝ}
    (hl : ∀ᶠ m : ℕ in atTop, a*(m.choose (k+1):ℝ) - L*(m:ℝ)^k ≤ f m)
    (hu : ∀ᶠ m : ℕ in atTop, f m ≤ b*(m.choose (k+1):ℝ) + U*(m:ℝ)^k) : a ≤ b := by
  by_contra! hba
  have horder : (fun m : ℕ => (m:ℝ)^k) =o[atTop] fun m => (m.choose (k+1):ℝ) := by
    have hp : (fun x : ℝ => x^k) =o[atTop] (fun x => x^(k+1)) :=
      isLittleO_pow_pow_atTop_of_lt k.lt_succ_self
    exact (hp.comp_tendsto tendsto_natCast_atTop_atTop).trans_isBigO (isTheta_choose (k+1)).2
  have heps : 0 < (a-b)/(2*(|L+U|+1)) := div_pos (sub_pos.2 hba) (by positivity)
  have hsmall := horder.bound heps
  have heps' : (|L+U|+1)*((a-b)/(2*(|L+U|+1))) = (a-b)/2 := by
    have hden : |L+U|+1 ≠ 0 := by positivity
    field_simp [hden]
  have hfalse : ∀ᶠ m : ℕ in atTop, False := by
    filter_upwards [hl,hu,hsmall,(eventually_ge_atTop (k+1) : ∀ᶠ m : ℕ in atTop, k+1 ≤ m)] with m h₁ h₂ hsm hm
    have hp : 0 ≤ (m:ℝ)^k := by positivity
    have hb : 0 < (m.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_pos hb] at hsm
    have hh : (L+U)*(m:ℝ)^k ≤ (|L+U|+1)*(m:ℝ)^k :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) hp
    have hmul := mul_le_mul_of_nonneg_left hsm (by positivity : 0 ≤ |L+U|+1)
    rw [← mul_assoc, heps'] at hmul
    have hpos : 0 < (a-b)*(m.choose (k+1):ℝ) := mul_pos (sub_pos.2 hba) hb
    linarith
  have ⟨_, h⟩ := hfalse.exists
  exact h

/-- A finite metadata class suffices to attain the effective dimension
among all templates of a given maximal cost. This uses the upper count
on the bounded class and the lower count from each individual template. -/
theorem template_maximum_from_encoding_bounds {H : Type*} (all : Set H) (small : Finset H)
    (hs : ∀ h ∈ small, h ∈ all) (E offset : H → ℕ) {s : ℕ} (hsPos : 0 < s)
    (f : ℕ → ℝ) (U : ℝ) (hn : ∃ h ∈ all, 0 < E h)
    (hUpper : ∀ᶠ m : ℕ in atTop, f m ≤ ((small.sup E : ℕ) : ℝ)*(m.choose s:ℝ) + U*(m:ℝ)^(s-1))
    (hLower : ∀ h ∈ all, ∀ᶠ m : ℕ in atTop,
      (E h:ℝ) * (∑ i ∈ range (s+1), (((m-offset h).choose i):ℝ)) ≤ f m) :
    ∃ h ∈ small, 0 < E h ∧ (∀ a ∈ all, E a ≤ E h) ∧
      (fun m => f m - (E h:ℝ)*(m.choose s:ℝ)) =O[atTop] (fun m => (m:ℝ)^(s-1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k+1 := ⟨s-1,by omega⟩
  simp only [Nat.add_sub_cancel] at hUpper ⊢
  let L (h : H) : ℝ := (E h:ℝ)*(offset h+k+1:ℕ)
  have hl (h : H) (hh : h ∈ all) : ∀ᶠ m : ℕ in atTop,
      (E h:ℝ)*(m.choose (k+1):ℝ) - L h*(m:ℝ)^k ≤ f m := by
    filter_upwards [hLower h hh, eventually_ge_atTop 1] with m hm hmp
    have hb := (abs_le.1 (choose_sum_fixed_offset_bound m (offset h) k hmp)).1
    have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (E h) : 0 ≤ (E h:ℝ))
    dsimp [L]
    linarith
  have hmax (h : H) (hh : h ∈ all) : E h ≤ small.sup E := by
    exact_mod_cast leading_coefficient_le_of_bounds (hl h hh) hUpper
  obtain ⟨h₀, hh₀, he₀⟩ := hn
  have hpos : 0 < small.sup E := he₀.trans_le (hmax h₀ hh₀)
  have hne : small.Nonempty := by
    by_contra! he
    rw [he, Finset.sup_empty] at hpos
    exact Nat.lt_irrefl _ hpos
  obtain ⟨h, hh, he⟩ := Finset.exists_mem_eq_sup small hne E
  refine ⟨h,hh,he ▸ hpos,fun a ha => he ▸ hmax a ha,?_⟩
  refine isBigO_iff.2 ⟨max (L h) U, ?_⟩
  filter_upwards [hl h (hs h hh), hUpper] with m hm hM
  have hp : 0 ≤ (m:ℝ)^k := by positivity
  rw [he] at hM
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_le]
  have hb₁ := mul_le_mul_of_nonneg_right (le_max_left (L h) U) hp
  have hb₂ := mul_le_mul_of_nonneg_right (le_max_right (L h) U) hp
  exact ⟨by linarith, by linarith⟩

open Lean in
run_cmd do
  for name in #[``choose_fixed_offset_bound, ``choose_sum_fixed_offset_bound,
      ``leading_coefficient_le_of_bounds, ``template_maximum_from_encoding_bounds] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
