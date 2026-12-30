import InfoTheory.Bridge.Coding

/-! Scalar estimates and the finite divergence expansion in Lemma 3. -/
noncomputable section
open Real
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Divergence

def phi (u : ℝ) := (1 + u) * log (1 + u) - u

private lemma deriv_add_one (x : ℝ) : HasDerivAt (fun u => 1 + u) 1 x := by
  simpa using (hasDerivAt_id' x).const_add (1:ℝ)

private lemma deriv_log {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun u => log (1+u)) (1 / (1+x)) x :=
  (deriv_add_one x).log (by linarith)

private lemma deriv_phi {x : ℝ} (hx : -1 < x) : HasDerivAt phi (log (1+x)) x := by
  have h := ((deriv_add_one x).mul (deriv_log hx)).sub (hasDerivAt_id' x)
  convert h using 1
  · rfl
  have hx' : 0 < 1+x := by linarith
  field_simp
  ring

private lemma at_min {a b : ℝ} {F G H : ℝ → ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (h₀ : G 0 = 0)
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt F (G x) x)
    (k : ∀ x ∈ Set.Icc a b, HasDerivAt G (H x) x)
    (m : ∀ x ∈ Set.Icc a b, 0 ≤ H x) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    F 0 ≤ F u := by
  have hmono : MonotoneOn G (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (k x hx).continuousAt.continuousWithinAt)
      (fun x hx => (k x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(k x (interior_subset hx)).deriv]
    exact m x (interior_subset hx)
  rcases le_total u 0 with hu' | hu'
  · have hsub : Set.Icc u 0 ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hb
    refine antitoneOn_of_deriv_nonpos (convex_Icc u 0)
      (fun x hx => (h x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (h x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      ?_ (Set.left_mem_Icc.mpr hu') (Set.right_mem_Icc.mpr hu') hu'
    intro x hx
    have hx' := interior_subset hx
    rw [(h x (hsub hx')).deriv]
    exact (hmono (hsub hx') ⟨ha,hb⟩ hx'.2).trans_eq h₀
  · have hsub : Set.Icc 0 u ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hu.2
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x hx => (h x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (h x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      ?_ (Set.left_mem_Icc.mpr hu') (Set.right_mem_Icc.mpr hu') hu'
    intro x hx
    have hx' := interior_subset hx
    rw [(h x (hsub hx')).deriv]
    exact h₀.symm.trans_le (hmono ⟨ha,hb⟩ (hsub hx') hx'.1)

theorem phi_bounds {u : ℝ} (hu : |u| < 1) :
    u^2/2 - |u|^3/6 ≤ phi u ∧ phi u ≤ u^2/(2*(1-|u|)) := by
  have hx : ∀ x ∈ Set.Icc (-|u|) |u|, -1 < x := fun x h => by linarith [h.1]
  have hmem : u ∈ Set.Icc (-|u|) |u| := ⟨by linarith [neg_le_abs u], le_abs_self u⟩
  have hc : 0 < 1-|u| := by linarith
  constructor
  · have hl := at_min (F := fun x => phi x - x^2/2 + x^3/6)
        (G := fun x => log (1+x) - x + x^2/2)
        (H := fun x => 1/(1+x) - 1 + x)
        (neg_nonpos.mpr (abs_nonneg u)) (abs_nonneg u) (by simp)
        (fun x h => by
          convert ((deriv_phi (hx x h)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 3 x).div_const 6) using 1
          norm_num; ring)
        (fun x h => by
          convert ((deriv_log (hx x h)).sub (hasDerivAt_id' x)).add
            ((hasDerivAt_pow 2 x).div_const 2) using 1
          norm_num)
        (fun x h => by
          have hp : 0 < 1+x := by linarith [hx x h]
          field_simp
          nlinarith [sq_nonneg x]) hmem
    simp [phi] at hl ⊢
    linarith [show u^3 ≤ |u|^3 by rw [← abs_pow]; exact le_abs_self _]
  · have hh := at_min (F := fun x => x^2/(2*(1-|u|)) - phi x)
        (G := fun x => x/(1-|u|) - log (1+x))
        (H := fun x => 1/(1-|u|) - 1/(1+x))
        (neg_nonpos.mpr (abs_nonneg u)) (abs_nonneg u) (by simp)
        (fun x h => by
          convert (((hasDerivAt_pow 2 x).div_const (2*(1-|u|))).sub (deriv_phi (hx x h))) using 1
          norm_num; field_simp)
        (fun x h => ((hasDerivAt_id' x).div_const _).sub (deriv_log (hx x h)))
        (fun x h => sub_nonneg.mpr (one_div_le_one_div_of_le hc (by linarith [h.1]))) hmem
    simpa [show phi 0 = 0 by simp [phi]] using hh

theorem phi_error {u : ℝ} (hu : |u| ≤ 1/2) :
    |phi u - u^2/2| ≤ |u|^3 := by
  have ⟨hl,hh⟩ := phi_bounds (u := u) (by linarith)
  rw [abs_le]
  constructor
  · linarith [show 0 ≤ |u|^3 by positivity]
  · apply sub_le_iff_le_add.mpr
    apply hh.trans
    rw [div_le_iff₀ (by linarith : 0 < 2*(1-|u|)), ← sq_abs]
    nlinarith [mul_nonneg (show 0 ≤ |u|^3 by positivity) (show 0 ≤ 1-2*|u| by linarith)]

theorem logtwo : 0 < log 2 := log_pos (by norm_num)

variable {A : Type*} [Fintype A]

theorem kl_sum (P Q : ProbDist A) :
    klDivergence P Q = ∑ a, P.pmf a * log2 (P.pmf a / Q.pmf a) := by
  unfold klDivergence
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · rename_i h
    simp [(P.nonneg a).antisymm h |>.symm]
  · rfl

theorem kl_phi (P Q : ProbDist A) (hq : ∀ a, 0 < Q.pmf a) :
    log 2 * klDivergence P Q = ∑ a, Q.pmf a * phi (P.pmf a / Q.pmf a - 1) := by
  rw [kl_sum, Finset.mul_sum]
  calc
    _ = ∑ a, (Q.pmf a * phi (P.pmf a / Q.pmf a - 1) + P.pmf a - Q.pmf a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [phi, add_sub_cancel, log2]
      have := hq a
      have := logtwo
      field_simp
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, P.sum_one, Q.sum_one, add_sub_cancel_right]

theorem kl_expansion (P Q : ProbDist A) (g : A → ℝ) (hq : ∀ a, 0 < Q.pmf a)
    (hg : ∀ a, P.pmf a = Q.pmf a * (1 + g a)) {t : ℝ} (ht : t ≤ 1/2)
    (hb : ∀ a, |g a| ≤ t) :
    |log 2 * klDivergence P Q - (∑ a, Q.pmf a * (g a)^2)/2| ≤ t^3 := by
  rw [kl_phi P Q hq, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, Q.pmf a * t^3 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hg, mul_div_cancel_left₀ _ (hq a).ne', add_sub_cancel_left, mul_div_assoc,
        ← mul_sub, abs_mul, abs_of_pos (hq a)]
      exact mul_le_mul_of_nonneg_left ((phi_error ((hb a).trans ht)).trans
        (pow_le_pow_left₀ (abs_nonneg _) (hb a) 3)) (hq a).le
    _ = _ := by rw [← Finset.sum_mul, Q.sum_one, one_mul]

def shape (u : ℝ) := if u = 0 then (1:ℝ)/2 else phi u / u^2

@[simp] theorem shape_zero : shape 0 = 1/2 := by simp [shape]

theorem shape_mul (u : ℝ) : shape u * u^2 = phi u := by
  by_cases h : u = 0
  · simp [h, phi]
  simp [shape,h]

theorem shape_cont : ContinuousAt shape 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε (1/2), by positivity, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero, lt_min_iff] at hx
  by_cases h : x = 0
  · simpa [h]
  rw [Real.dist_eq, shape_zero]
  refine lt_of_le_of_lt ?_ hx.1
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero h)
  rw [← abs_of_pos (sq_pos_of_ne_zero h), ← abs_mul, abs_of_pos (sq_pos_of_ne_zero h),
    sub_mul, shape_mul, one_div, inv_mul_eq_div, ← sq_abs, ← pow_succ']
  simpa only [sq_abs] using phi_error hx.2.le

def coeff (q e : ℝ) := shape (e/q) / (q * log 2)

theorem coeff_cont {T : Type*} [TopologicalSpace T] {t : T} {q e : T → ℝ}
    (hq : ContinuousAt q t) (he : ContinuousAt e t) (hp : 0 < q t) (hz : e t = 0) :
    ContinuousAt (fun a => coeff (q a) (e a)) t := by
  have hc : ContinuousAt shape (e t / q t) := by simpa [hz] using shape_cont
  exact (hc.comp (f := e / q) (he.div hq hp.ne')).div
    (hq.mul continuousAt_const) (mul_pos hp logtwo).ne'

theorem coeff_identity {q : ℝ} (hq : 0 < q) (e : ℝ) :
    (q+e) * log2 ((q+e)/q) = coeff q e * e^2 + e/log 2 := by
  have hl := shape_mul (e/q)
  rw [phi, show 1 + e/q = (q+e)/q by field_simp] at hl
  unfold log2 coeff
  have := logtwo
  field_simp at hl ⊢
  linarith

run_cmd do
  for result in [``phi_bounds, ``phi_error, ``kl_phi, ``kl_expansion, ``shape_cont, ``coeff_cont,
      ``coeff_identity] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Divergence
