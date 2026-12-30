module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Cubic
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Growing

/-! Achievability limits along prime sequences. The prime distribution
input and the exponential-sum inputs remain explicit. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Filter Real
open scoped Topology

def PrimeApproximation := ∀ c : ℝ, 1 ≤ c → ∃ p : ℕ → ℕ,
    (∀ᶠ n in atTop, (p n).Prime ∧ c*n < p n) ∧
    Tendsto (fun n => (p n : ℝ)/n) atTop (𝓝 c)

variable {K : ℕ} {α C : ℝ}

theorem shifted_limit (hpr : PrimeApproximation)
    (hq : ∀ p : ℕ, ∀ [Fact p.Prime], 3 < p → Quadratic p C)
    (hc : 0 ≤ C) (ha : 0 < α) (D : ℕ → Set Circle)
    {t : ℝ} (ht : C * √(max 1 (K*α)) < t) :
    ∀ᶠ n : ℕ in atTop,
       dopplerTheta K n ⌊α*n⌋₊ (D n) / √n < t ∧ discrete K n ⌊α*n⌋₊ / √n < t := by
  let c := max 1 (K*α)
  have hc1 : 1 ≤ c := le_max_left _ _
  obtain ⟨p,hp,hr⟩ := hpr c hc1
  have hb := (hr.sqrt.const_mul C).eventually (gt_mem_nhds ht)
  have hs := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_gt_atTop t)
  filter_upwards [hb,hp,hs, eventually_ge_atTop 4,
    (tendsto_nat_floor_mul_atTop α ha).eventually (eventually_ge_atTop 1)] with n hn hP hS hn4 hz
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast show 0 < n by omega
  have hn' : n < p n := by
    exact_mod_cast lt_of_le_of_lt (le_mul_of_one_le_left hn0.le hc1) hP.2
  have hkn : K*⌊α*n⌋₊ < p n := by
    have h : (K : ℝ)*⌊α*n⌋₊ < p n := calc
      _ ≤ K*(α*n) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
      _ = K*α*n := by ring
      _ ≤ c*n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn0.le
      _ < _ := hP.2
    exact_mod_cast h
  have hsn := Real.sqrt_pos.mpr hn0
  change C * √((p n : ℝ)/n) < t at hn
  rw [Real.sqrt_div' _ hn0.le, ← mul_div_assoc] at hn
  change t < √n at hS
  have hl : C * √(p n) < n := by
    have hh := (div_lt_iff₀ hsn).mp (hn.trans hS)
    rwa [Real.mul_self_sqrt hn0.le] at hh
  let _ : Fact (p n).Prime := ⟨hP.1⟩
  let _ : NeZero n := ⟨by omega⟩
  have hu := shiftChirp_atlas (by omega : 3 < p n) hn' hkn hz hc (hq _ (by omega)) hl (D n)
  rw [discrete,dite_eq_right (NeZero.ne n)]
  exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right hu.2.1 hsn.le) hn,
    lt_of_le_of_lt (div_le_div_of_nonneg_right hu.2.2 hsn.le) hn⟩

theorem cubic_completion_limit {p : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun n => (p n : ℝ)/n) atTop (𝓝 c)) :
    Tendsto (fun n => 2*√(p n)*burden (p n) / (√n * log n)) atTop (𝓝 (4/π * √c)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have he := hr.sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hn)
  rw [sub_zero] at he
  have hd := (he.log hc.ne').div_atTop hl
  have hu := ((hd.add_const 1).const_mul (2/π)).add
    ((tendsto_const_nhds (x := 2 + 2/π)).div_atTop hl)
  have hv := (hr.sqrt.const_mul 2).mul hu
  rw [show 2*√c * (2/π * (0+1) + 0) = 4/π * √c by ring] at hv
  apply hv.congr'
  filter_upwards [he.eventually (lt_mem_nhds hc),eventually_ge_atTop 2] with n hp hn
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast show 1 < n by omega
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog := log_pos hn1
  change 0 < (p n : ℝ)/n - 2/n at hp
  rw [← sub_div] at hp
  have hp' : 0 < (p n : ℝ)-2 := (div_pos_iff_of_pos_right hn0).mp hp
  change 2*√((p n : ℝ)/n) * (2/π * (log ((p n : ℝ)/n-2/n)/log n + 1) +
      (2+2/π)/log n) = _
  rw [← sub_div, log_div hp'.ne' hn0.ne', Real.sqrt_div' _ hn0.le]
  unfold burden
  have := pi_pos
  have := Real.sqrt_pos.mpr hn0
  field_simp
  ring

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
