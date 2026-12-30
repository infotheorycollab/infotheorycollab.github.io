import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateWord

/-! An inverse binary rate with shortfall controlled by the actual one-sided optimality budget, independent of the key. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def moderateGap (a : ℝ) (n : ℕ) := (n:ℝ)^a + log n

theorem moderate_inverse {A D V ε a : ℝ} {M : ℕ → ℕ}
    (ha : 0 < A) (hd : 0 < D) (ha' : a ≤ 1/4) (hop : fixedKeyOptimal A D V ε a M) :
    ∃ H > 0, ∀ᶠ n : ℕ in atTop, ∃ x ≥ 1, log (M n) = binaryRate D V ε x ∧
      A*√n ≤ x + H*moderateGap a n := by
  obtain ⟨C,hC,h⟩ : ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      fixedKeyTarget A D V ε n - C*moderateGap a n ≤ log (M n) := by
    unfold fixedKeyOptimal at hop
    split at hop
    · exact hop
    next he =>
      have hq : a = 1/4 := le_antisymm ha' (not_lt.mp he)
      refine ⟨1,zero_lt_one,?_⟩
      filter_upwards [hop 1 zero_lt_one,eventually_ge_atTop 1] with n hn hp
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hp
      rw [moderateGap,hq]
      linarith only [hn,log_nonneg hn']
  let b := √V * gaussQinv (1-ε)
  let H := (C+1+b^2/(2*D))/(D/2)
  have hh : 0 < H := by unfold H; positivity
  let p := A*D/2
  have hp : 0 < p := by unfold p; positivity
  have ht : Tendsto (fun n : ℕ => p*√n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨H,hh,?_⟩
  filter_upwards [hop.firstOrder p (by unfold p; linarith only [hp,show p = A*D/2 from rfl]),
    h,ht.eventually (eventually_ge_atTop (binaryRate D V ε 1)),
    hs.eventually (eventually_ge_atTop A),hl.eventually (eventually_ge_atTop 1)]
    with n hm hu h1 h2 h3
  obtain ⟨x,hx,hxm⟩ := binaryRate_exists_ge hd le_rfl (h1.trans hm)
  refine ⟨x,hx,hxm,?_⟩
  have hg : 1 ≤ moderateGap a n := h3.trans (le_add_of_nonneg_left (by positivity))
  rcases le_total (A*√n) x with hle|hle
  · exact hle.trans (le_add_of_nonneg_right (mul_nonneg hh.le (zero_le_one.trans hg)))
  have hx0 := zero_lt_one.trans_le hx
  have hn : x ≤ (n:ℝ) := hle.trans ((mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (Nat.cast_nonneg _)))
  have hlog := (log_le_log hx0 hn).trans (show log n ≤ moderateGap a n from
    le_add_of_nonneg_left (by positivity))
  have hq : √(√n) = (n:ℝ)^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have he : fixedKeyTarget A D V ε n = D*(A*√n)+b*√(A*√n) := by
    unfold fixedKeyTarget b
    rw [sqrt_mul ha.le,sqrt_mul ha.le,hq]; ring
  rw [he] at hu
  let y := √(A*√n)-√x
  have hy : y^2 ≤ A*√n-x := by
    unfold y
    nlinarith only [sq_sqrt (show 0 ≤ A*√n by positivity),sq_sqrt hx0.le,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) (sqrt_nonneg x)]
  have hb : -(b*y) ≤ D/2*(A*√n-x)+b^2/(2*D) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*D)]
    linarith only [sq_nonneg (D*y+b),mul_le_mul_of_nonneg_left hy (sq_nonneg D)]
  have hb' := mul_le_mul_of_nonneg_left hg (show 0 ≤ b^2/(2*D) by positivity)
  have hh' : H*(D/2)*moderateGap a n = (C+1+b^2/(2*D))*moderateGap a n := by
    rw [show H*(D/2) = C+1+b^2/(2*D) from div_mul_cancel₀ _ (half_pos hd).ne']
  apply (mul_le_mul_iff_right₀ (half_pos hd)).mp
  unfold y at hb
  change log (M n) = D*x + b*√x + (if 0 < V then (1:ℝ)/2 else 0)*log x at hxm
  split at hxm <;> linarith only [hxm,hu,hlog,log_nonneg hx,hb,hb',hh']

end
open Lean in
run_cmd do
  for decl in [``moderateGap,
      ``moderate_inverse] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
