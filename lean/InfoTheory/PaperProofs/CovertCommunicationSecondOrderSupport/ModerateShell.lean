import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateMixed

/-! Fixed reference shell score acceptance, including floor and variance corrections at order n^(−1/2). -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_shell (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {A L : ℝ} (ha : 0 < A) (hl : 0 < L) (t : ℝ) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Bool,
      binaryWeight x = ⌊A*√n⌋₊ →
      eventMass (dmcRow (W.power n) x) (moderateAccept W n t L) ≤
        stdNormalCDF (t-A*√χ)+C/√n := by
  intro χ
  have hp : 0 < χ := hχ
  obtain ⟨B,hb,D,hbe⟩ := moderate_mixed W hw
  let E := A*|D|/√χ
  have he : 0 ≤ E := by unfold E; positivity
  let u := t-A*√χ
  let H := L+χ+|u| * E
  have hh : 0 < H := by unfold H; positivity
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨2*(H+B)/√χ,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (2*E/√χ)),eventually_gt_atTop 0]
    with n hn hn' x hx
  let w := (binaryWeight x:ℝ)
  let R := √(n:ℝ)*√χ
  have hr : 0 < R := by unfold R; positivity
  have hr' : 2*E ≤ R := (div_le_iff₀ (sqrt_pos.mpr hp)).mp hn
  have hs : R^2 = n*χ := by unfold R; rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt hp.le]
  have hw1 : w ≤ A*√n := by unfold w; rw [hx]; exact Nat.floor_le (by positivity)
  have hw2 : A*√n ≤ w+1 := by unfold w; rw [hx]; exact (Nat.lt_floor_add_one _).le
  let V := n*χ+w*D
  have hd : |w*D| ≤ R*E := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w by unfold w; positivity)]
    refine (mul_le_mul_of_nonneg_right hw1 (abs_nonneg D)).trans_eq ?_
    unfold R E
    field_simp
  have hpos : 0 < V := by
    unfold V
    nlinarith only [hs,(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hr' hr.le,sq_pos_of_pos hr]
  have hlow : R ≤ 2*√V := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (2:ℝ),sq_sqrt hpos.le]
    unfold V
    linarith only [hs,(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hr' hr.le,sq_nonneg R]
  have hdiff : |R-√V| ≤ E := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < R+√V)).mp
    rw [← abs_of_pos (show 0 < R+√V by positivity),← abs_mul,abs_of_pos (show 0 < R+√V by positivity)]
    rw [show (R-√V)*(R+√V) = -(w*D) by
      rw [mul_comm,← sq_sub_sq,hs,sq_sqrt hpos.le]; unfold V; ring,abs_neg]
    linarith only [hd,mul_nonneg he (sqrt_nonneg V)]
  let a := (t*√χ*√n+L-w*χ)/√V
  have hgap : a-u ≤ H/√V := by
    have hh' := (le_abs_self (u*(R-√V))).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _) :
        |u*(R-√V)| ≤ |u| * E)
    have hu : u*R = t*√χ*√n-A*√n*χ := by
      unfold u R
      rw [sub_mul,show A*√χ*(√n*√χ) = A*√n*(√χ)^2 by ring,sq_sqrt hp.le]
      ring
    unfold a H
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [hu,hh',mul_le_mul_of_nonneg_right hw2 hp.le]
  have hnorm : stdNormalCDF a ≤ stdNormalCDF u + H/√V := by
    rcases le_total a u with h|h
    · exact (multiTesting_cdf_strict.monotone h).trans (le_add_of_nonneg_right (by positivity))
    have hinc : stdNormalCDF a - stdNormalCDF u ≤ a-u :=
      (normalCDF_increment_bounds h (show -(|u|+|a|) ≤ u by linarith [abs_nonneg a,neg_le_abs u])
        (by linarith [abs_nonneg u,le_abs_self a])).2
    linarith only [hinc,hgap]
  refine (hbe n x t L hpos).trans ((add_le_add hnorm le_rfl).trans ?_)
  rw [add_assoc,← add_div,div_div]
  apply add_le_add le_rfl
  rw [mul_comm (√χ),div_le_div_iff₀ (by positivity) (by positivity)]
  change (H+B)*R ≤ _
  linarith only [mul_le_mul_of_nonneg_left hlow (show 0 ≤ H+B by positivity)]

end
open Lean in
run_cmd do
  for decl in [``moderate_shell] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
