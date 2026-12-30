import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitLocal

/-! Lemma 8. Changing variables on the first interval controls the
integral up to u = 1 without differentiating the BEC profile there. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Set
noncomputable section

def renewalProfile (N : ℕ) (x : ℝ) :=
  if x ≤ 1 then 1-x+x/(2*N+1) else (2-x)^2/(2*N+1)

def renewalJ (F : ℝ → ℝ) (N : ℕ) := ∫ x in (0:ℝ)..2, F (renewalProfile N x)

lemma renewal_profile_continuous (N : ℕ) : Continuous (renewalProfile N) := by
  unfold renewalProfile
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro x hx
  change x = 1 at hx
  rw [hx]
  ring

lemma renewal_split {F : ℝ → ℝ} (hc : Continuous F) (N : ℕ)
    {δ : ℝ} (hd : δ = 1/(2*N+1)) (hu : δ < 1) :
    renewalJ F N =
      (∫ u in δ..1, F u)/(1-δ) + ∫ u in (0:ℝ)..1, F (δ*u^2) := by
  have h : Continuous (fun x => F (renewalProfile N x)) := hc.comp (renewal_profile_continuous N)
  unfold renewalJ
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 1)
    (h.intervalIntegrable 1 2)]
  congr 1
  · calc
      _ = ∫ x in (0:ℝ)..1, F (1-(1-δ)*x) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro x hx
        dsimp only [renewalProfile]
        rw [ite_eq_left hx.2,hd]
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_mul F (sub_ne_zero.mpr hu.ne') 1,
          mul_one,sub_sub_cancel,mul_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
  calc
    _ = ∫ x in (1:ℝ)..2, F (δ*(2-x)^2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
      intro x hx
      dsimp only [renewalProfile]
      rw [hd]
      congr 1
      split
      · rw [show x = 1 by linarith [hx.1]]
        ring
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => F (δ*u^2)) 2]
      norm_num

lemma renewal_main {F : ℝ → ℝ} {J δ : ℝ} (hF : ProfileData F J) (hc : Continuous F)
    (hd : 0 < δ) (hu : δ ≤ 1/3) :
    J ≤ (∫ u in δ..1, F u)/(1-δ) ∧
    (∫ u in δ..1, F u)/(1-δ) ≤ J + 3*δ/8 := by
  have h1 : δ ≤ 1 := by linarith
  have hp : 0 < 1-δ := by linarith
  have ht := profile_tail F hF.mono hd.le h1
  rw [hF.area] at ht
  have hi : (∫ u in δ..1, F u) ≤ J := by
    rw [← hF.area,← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ 1)]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hd.le fun u _ => hF.nonneg u)
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  have hJ : J ≤ 3/8*(1-δ) := by linarith [hF.upper]
  exact ⟨by linarith only [ht],by linarith only [hi,mul_le_mul_of_nonneg_left hJ hd.le]⟩

lemma renewal_tail {F : ℝ → ℝ} {J δ : ℝ} (hF : ProfileData F J) (hc : Continuous F)
    (h : ∀ u, 0 ≤ u → u ≤ 1 → F u ≤ u) (hd : 0 < δ) (hu : δ ≤ 1/3) :
    0 ≤ (∫ u in (0:ℝ)..1, F (δ*u^2)) ∧
    (∫ u in (0:ℝ)..1, F (δ*u^2)) ≤ δ/3 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun u _ => hF.nonneg _),?_⟩
  calc
    _ ≤ ∫ u in (0:ℝ)..1, δ*u^2 := by
      have h1 : Continuous (fun u : ℝ => δ*u^2) := by fun_prop
      refine intervalIntegral.integral_mono_on zero_le_one ((hc.comp h1).intervalIntegrable _ _)
        (h1.intervalIntegrable _ _) (fun u hu' => h _ (by positivity) ?_)
      exact (mul_le_of_le_one_right hd.le (pow_le_one₀ hu'.1 hu'.2)).trans (by linarith)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_pow]
      norm_num
      ring

theorem renewal_area {F : ℝ → ℝ} {J : ℝ} (hF : ProfileData F J) (hc : Continuous F)
    (h : ∀ u, 0 ≤ u → u ≤ 1 → F u ≤ u) (N : ℕ) (hN : 1 ≤ N) :
    J ≤ renewalJ F N ∧ renewalJ F N < J+1/(2*N+1) := by
  let δ : ℝ := 1/(2*N+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/3 := by
    unfold δ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show 1 ≤ (N:ℝ) by exact_mod_cast hN]
  obtain ⟨hl,hr⟩ := renewal_main hF hc hd hu
  obtain ⟨hl',hr'⟩ := renewal_tail hF hc h hd hu
  change J ≤ renewalJ F N ∧ renewalJ F N < J+δ
  rw [renewal_split hc N (δ := δ) rfl (by linarith)]
  constructor <;> linarith only [hl,hr,hl',hr',hd]

theorem renewal_areas (N : ℕ) (hN : 1 ≤ N) :
    (Real.log 2-1/2 ≤ renewalJ deficit N ∧
      renewalJ deficit N < Real.log 2-1/2+1/(2*N+1)) ∧
    (1/6 ≤ renewalJ (fun u => u^2/2) N ∧
      renewalJ (fun u => u^2/2) N < 1/6+1/(2*N+1)) := by
  constructor
  · exact renewal_area profile_bec (by unfold deficit; fun_prop)
      (fun _ => deficit_linear) N hN
  exact renewal_area profile_bsc (by fun_prop) (fun u hu h1 => by nlinarith) N hN

end
run_cmd do
  for result in #[``renewal_profile_continuous, ``renewal_split, ``renewal_main, ``renewal_tail,
      ``renewal_area, ``renewal_areas] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
