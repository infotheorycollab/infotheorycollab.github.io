import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryPair
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PairAveraging

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Filter Topology
noncomputable section

/-- Finite-code attainment, including blocklength zero. -/
theorem noisy_attained {m n : ℕ} (hm : 0 < m) (p q : ℝ) :
    ∃ (enc : FeedbackEncoder m n) (dec : Decoder m n),
      noisyMinError p q n m = noisyAvgError p q enc dec := by
  classical
  let codes : Finset (FeedbackEncoder m n × Decoder m n) := Finset.univ
  have hne : codes.Nonempty :=
    ⟨⟨fun _ _ _ => false, fun _ => ⟨0, hm⟩⟩, Finset.mem_univ _⟩
  obtain ⟨⟨enc, dec⟩, _, hmin⟩ :=
    Finset.exists_min_image codes (fun c => noisyAvgError p q c.1 c.2) hne
  refine ⟨enc, dec, IsLeast.csInf_eq ⟨⟨enc, dec, rfl⟩, ?_⟩⟩
  rintro _ ⟨other, decode, rfl⟩
  exact hmin (other, decode) (Finset.mem_univ _)

theorem noisy_error_unit {m n : ℕ} (hm : 0 < m) {p q : ℝ}
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) :
    0 ≤ noisyMinError p q n m ∧ noisyMinError p q n m ≤ 1 := by
  obtain ⟨enc,dec,h⟩ := noisy_attained (n := n) hm p q
  rw [h]
  have hi (i : Fin m) : 0 ≤ messageError p q enc dec i ∧ messageError p q enc dec i ≤ 1 := by
    rw [← observed_error]
    have hw (y : Fin n → Obs) : 0 ≤ path (observed p q enc i) y :=
      Finset.prod_nonneg fun t _ => (trueStep_pos hp hq _ _).le
    have hk : ∑ y, path (observed p q enc i) y = 1 := by
      apply path_mass
      intro t x
      unfold observed
      cases enc t i (Prod.snd ∘ x) <;> simp [trueStep,Fintype.sum_prod_type] <;> ring
    constructor
    · exact Finset.sum_nonneg fun y _ => by split <;> simp [hw]
    · exact le_trans (Finset.sum_le_sum fun y _ => by split <;> simp [hw]) hk.le
  change 0 ≤ 1/(m:ℝ) * ∑ i, messageError p q enc dec i ∧
      1/(m:ℝ) * (∑ i, messageError p q enc dec i) ≤ 1
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hi i).1)
  · have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hi i).2)
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    rw [one_div, inv_mul_le_iff₀ hm']
    simpa using hb

theorem plotkin_bounds (m : ℕ) (hm : 2 ≤ m) :
    1/2 ≤ plotkinFraction m ∧ plotkinFraction m ≤ 1/2 + 1/(2*((m:ℝ)-1)) := by
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hp : 0 < (m:ℝ) * (m-1) := mul_pos (by linarith) (by linarith)
  have he : 1/2 + 1/(2*((m:ℝ)-1)) = (m:ℝ)^2/2 / ((m:ℝ)*(m-1)) := by
    have h₁ : (m:ℝ) ≠ 0 := by linarith
    have h₂ : (m:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  unfold plotkinFraction
  rw [he, le_div_iff₀ hp, div_le_div_iff_of_pos_right hp, Nat.cast_sub (show m/2 ≤ m by omega)]
  have h₁ : 2*(↑(m/2 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
  have h₂ : (m:ℝ) ≤ 2*(↑(m/2 : ℕ) : ℝ)+1 := by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
  have h₃ : ((m:ℝ)-2*(↑(m/2 : ℕ) : ℝ))^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  constructor <;> nlinarith [sq_nonneg ((m:ℝ)-2*(↑(m/2 : ℕ) : ℝ))]

theorem plotkin_limit : Tendsto plotkinFraction atTop (𝓝 (1/2)) := by
  have h₁ : Tendsto (fun m : ℕ => 2*((m:ℝ)-1)) atTop atTop :=
    by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [eventually_ge_atTop 2] with n hn
      have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop h₁
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun m : ℕ => 1/2 + 1/(2*((m:ℝ)-1))) atTop (𝓝 (1/2)) by
      simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).add h₂)
  · exact (eventually_ge_atTop 2).mono fun m hm => (plotkin_bounds m hm).1
  · exact (eventually_ge_atTop 2).mono fun m hm => (plotkin_bounds m hm).2

def upperExponent (p q : ℝ) (M : ℕ → ℕ) :=
  limsup (fun n => -Real.log (noisyMinError p q n (M n)) / (n : ℝ)) atTop

theorem converse_limit {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 2 ≤ M n)
    (C : ℕ → ℝ) (c V : ℝ) (hc : Tendsto C atTop (𝓝 c))
    (H : ∀ n, 2 ≤ M n → ∀ (enc : FeedbackEncoder (M n) n) (dec : Decoder (M n) n),
      -Real.log (2 * noisyAvgError p q enc dec) ≤ (n : ℝ) * C n + 2 * Real.sqrt ((n : ℝ)*V)) :
    upperExponent p q M ≤ c := by
  let E := fun n => -Real.log (noisyMinError p q n (M n)) / (n : ℝ)
  have h₀ : ∀ᶠ n in atTop, 0 ≤ E n := by
    filter_upwards [hM] with n hn
    have h := noisy_error_unit (n := n) (m := M n) (by omega) hp hq
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos h.1 h.2)) (by positivity)
  let D := fun n : ℕ => C n + 2 * Real.sqrt (V / (n:ℝ)) + Real.log 2 / n
  have hD : Tendsto D atTop (𝓝 c) := by
    have hV := (tendsto_const_nhds (x := V)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hl := (tendsto_const_nhds (x := Real.log 2)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [D] using (hc.add ((tendsto_const_nhds (x := (2:ℝ))).mul hV.sqrt)).add hl
  have hle : ∀ᶠ n in atTop, E n ≤ D n := by
    filter_upwards [hM,eventually_gt_atTop 0] with n hm hn
    obtain ⟨enc,dec,he⟩ := noisy_attained (n := n) (m := M n) (by omega) p q
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog (x : ℝ) : -Real.log x ≤ -Real.log (2*x) + Real.log 2 := by
      by_cases hx : x = 0
      · simp [hx, Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
      rw [Real.log_mul (by norm_num) hx]
      linarith
    have hs : Real.sqrt ((n:ℝ)*V) = (n:ℝ) * Real.sqrt (V/n) := by
      rw [show (n:ℝ)*V = (n:ℝ)^2*(V/n) by field_simp,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
    unfold E D
    rw [he, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    have hf := H n hm enc dec
    rw [hs] at hf
    linarith only [hf,hlog (noisyAvgError p q enc dec)]
  exact (limsup_le_limsup hle (IsCoboundedUnder.of_frequently_ge h₀.frequently)
    hD.isBoundedUnder_le).trans_eq hD.limsup_eq

end
open Lean Elab Command in
run_cmd do
  for result in #[``noisy_attained, ``noisy_error_unit, ``plotkin_limit, ``converse_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
