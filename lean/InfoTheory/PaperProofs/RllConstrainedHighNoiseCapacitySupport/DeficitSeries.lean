import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortProfile

/-! Lemma 3(a). The even series extends continuously to both endpoints
by a summable bound uniform on the closed interval. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

def deficitTerm (n : ℕ) (x : ℝ) := x^(2*n+2)/((2*(n:ℝ)+2)*(2*n+1))

lemma deficit_series_open {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => deficitTerm n x) (deficit x) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have h1 := (Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_left (x/2)
  have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x^2| < 1 by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)).mul_left (1/2)
  convert h1.sub h2 using 1
  · funext n
    unfold deficitTerm
    rw [← pow_mul,show 2*(n+1) = 2*n+2 by omega,pow_succ x (2*n+1)]
    field_simp
    ring
  rw [show 1-x^2 = (1+x)*(1-x) by ring,
    Real.log_mul (by linarith : 1+x ≠ 0) (by linarith : 1-x ≠ 0)]
  unfold deficit Real.binEntropy
  rw [show 1-(1-x)/2 = (1+x)/2 by ring,Real.log_inv,Real.log_inv,
    Real.log_div (by linarith : 1-x ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by linarith : 1+x ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  ring

lemma deficit_term_bound (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖deficitTerm n x‖ ≤ 1/((n:ℝ)+1)^2 := by
  rw [Real.norm_eq_abs,deficitTerm,abs_div,abs_of_pos (by positivity :
    0 < (2*(n:ℝ)+2)*(2*n+1)),abs_pow]
  exact div_le_div₀ zero_le_one (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
    (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma shifted_square_summable : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h.summable

theorem deficit_series {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n => deficitTerm n x) (deficit x) := by
  have hc : ContinuousOn (fun u => ∑' n, deficitTerm n u) (Icc (-1:ℝ) 1) :=
    continuousOn_tsum (fun n => by unfold deficitTerm; fun_prop)
      shifted_square_summable deficit_term_bound
  have he : EqOn (fun u => ∑' n, deficitTerm n u) deficit (Ioo (-1:ℝ) 1) :=
    fun _ hu => (deficit_series_open (abs_lt.mpr hu)).tsum_eq
  have ht := he.of_subset_closure hc short_bec.cont.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)])
  have hm : x ∈ Icc (-1:ℝ) 1 := abs_le.mp hx
  have hs : Summable (fun n => deficitTerm n x) := .of_norm_bounded shifted_square_summable
    (fun n => deficit_term_bound n x hm)
  rw [← ht hm]
  exact hs.hasSum

end
run_cmd do
  for result in #[``deficit_series_open, ``deficit_term_bound, ``shifted_square_summable, ``deficit_series] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
