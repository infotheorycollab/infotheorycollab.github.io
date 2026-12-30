module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Parabolic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomially growing families. Only a fixed small fraction of delays is
used at a time. Letting that fraction tend to zero after the length tends
to infinity avoids a uniform-in-the-window limit. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Filter Finset
open scoped Topology

variable {K N M Z r : ℕ}

theorem discrete_nonneg [NeZero K] [NeZero N] (Z : ℕ) :
    0 ≤ discrete K N Z := by
  let _ : Nonempty (Family K N) := ⟨flat K N⟩
  rw [discrete, dite_eq_right (NeZero.ne N)]
  exact le_ciInf (fun F => peak_nonneg F Z)

theorem block_estimate [NeZero K] [NeZero N] [NeZero M]
    (hm : M ≤ Z) (hn : M + r ≤ N) (hr : 2 ≤ r) :
    (r.factorial : ℝ) * (1 - (M : ℝ)/N - (r : ℝ)/N)^r -
      ((N : ℝ)^(r-2) / K) / ((M : ℝ)/N) ≤
    (discrete K N Z / Real.sqrt N)^(2*r-2) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hk' : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hm' : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  let w : Fin M → ℝ := fun _ => 1
  let R := (r.factorial : ℝ) * ((N : ℝ) - M - r)^r
  have h₁ : weighted w N (fun n => n) ≤ M^2 * (N : ℝ) := by
    calc
      _ ≤ ∑ _a : Fin M, ∑ _b : Fin M, (N : ℝ) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        simp [w, overlap]
      _ = _ := by simp; ring
  have h₂ : M^2 * R ≤ weighted w N (P r) := by
    calc
      _ = ∑ _a : Fin M, ∑ _b : Fin M, R := by simp; ring
      _ ≤ _ := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        simp only [w, one_mul]
        apply le_trans _ (factorial_lower _ _)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← Nat.cast_sub (by omega : M ≤ N), ← Nat.cast_sub (by omega : r ≤ N-M)]
        exact_mod_cast le_trans (Nat.pow_le_pow_left
          (by unfold overlap; omega : N-M-r ≤ overlap N a b + 1 - r) r)
            (Nat.pow_sub_le_descFactorial _ _)
  rw [discrete, dite_eq_right (NeZero.ne N), div_pow, le_div_iff₀ (by positivity)]
  apply minimax_pow
  intro F
  let T := peak F Z ^ (2*r-2)
  have ht : 0 ≤ T := pow_nonneg (peak_nonneg _ _) _
  have hu := (total_lower F r (w := w) (by simp [w])).trans
    (total_upper F (Or.inl hm) (by omega : 1 ≤ r) (w := w) (by simp [w]))
  rw [show squares w = (M : ℝ) by simp [squares,w]] at hu
  have hv : (K : ℝ) * N * M^2 * R ≤
      T * N * (K * (M^2 * (N : ℝ))) + (N : ℝ)^(2*r)*M := by
    apply le_of_mul_le_mul_left _ hk'
    have he := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (K : ℝ)^2*N by positivity)
    have hf := mul_le_mul_of_nonneg_left
      (show K * weighted w N (fun n => n) - N * (M : ℝ) ≤ K * (M^2 * (N : ℝ)) by
        exact le_trans (sub_le_self _ (by positivity)) (mul_le_mul_of_nonneg_left h₁ hk'.le))
      (show 0 ≤ K * (T * (N : ℝ)) by positivity)
    change _ ≤ K * (T * N * _ + _) at hu
    linarith only [hu, he, hf]
  change _ ≤ T
  apply le_of_mul_le_mul_left _ (show 0 < (K : ℝ) * N^2 * M^2 by positivity)
  rw [show Real.sqrt N ^ (2*r-2) = (N : ℝ)^(r-1) by
        rw [show 2*r-2 = 2*(r-1) by omega, pow_mul, Real.sq_sqrt hn'.le]]
  have he : ((K : ℝ) * N^2 * M^2) *
      ((r.factorial * (1 - (M : ℝ)/N - (r : ℝ)/N)^r -
        ((N : ℝ)^(r-2) / K) / ((M : ℝ)/N)) * (N : ℝ)^(r-1)) =
      K * N * M^2 * R - (N : ℝ)^(2*r)*M := by
    rw [show 1 - (M : ℝ)/N - (r : ℝ)/N = ((N : ℝ)-M-r)/N by field_simp,
        div_pow, show (N : ℝ)^(2*r) = (N : ℝ)^r * (N : ℝ)^r by rw [← pow_add, two_mul],
        show (N : ℝ)^r = (N : ℝ)^(r-2) * N^2 by rw [← pow_add, show r-2+2=r by omega],
        show (N : ℝ)^(r-1) = (N : ℝ)^(r-2) * N by rw [← pow_succ, show r-2+1=r-1 by omega]]
    unfold R
    field_simp
  rw [he]
  linarith only [hv]

theorem block_limit (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, k n ≠ 0) (hr : 2 ≤ r)
    (hg : Tendsto (fun n : ℕ => (n : ℝ)^(r-2) / k n) atTop (𝓝 0))
    {α : ℝ} (ha : 0 < α) :
    liminfGe (fun n => discrete (k n) n ⌊α*n⌋₊ / Real.sqrt n)
      ((r.factorial : ℝ)^((↑(2*r-2 : ℕ) : ℝ)⁻¹)) := by
  intro t ht
  have hp : 2*r-2 ≠ 0 := by omega
  by_cases ht0 : t < 0
  · filter_upwards [hk, eventually_ge_atTop 1] with n hkn hn
    let _ : NeZero (k n) := ⟨hkn⟩
    let _ : NeZero n := ⟨by omega⟩
    exact lt_of_lt_of_le ht0 (div_nonneg (discrete_nonneg _) (Real.sqrt_nonneg _))
  have ht' := pow_lt_pow_left₀ ht (le_of_not_gt ht0) hp
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hp] at ht'
  have he : ∀ᶠ b : ℝ in 𝓝[>] 0, t^(2*r-2) < (r.factorial : ℝ) * (1-b)^r := by
    have hh : Continuous (fun b : ℝ => (r.factorial : ℝ) * (1-b)^r) := by fun_prop
    exact ((hh.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simpa using ht'))
  obtain ⟨b,hb,hba,hb1,htb⟩ :=
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds |>.and
      (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and he))).exists
  change 0 < b at hb
  let m := fun n : ℕ => ⌊b*n⌋₊
  have hm : Tendsto (fun n : ℕ => (m n : ℝ)/n) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (r : ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz := ((tendsto_const_nhds (x := (r.factorial : ℝ))).mul
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hm).sub hq).pow r)).sub (hg.div hm hb.ne')
  filter_upwards [hk, eventually_ge_atTop 1, (tendsto_nat_floor_mul_atTop b hb).eventually
    (eventually_ge_atTop 1), (hm.add hq).eventually (gt_mem_nhds (by simpa using hb1 : b+0 < 1)),
    hz.eventually (lt_mem_nhds (by simpa using htb))] with n hkn hn hmn hn' hbnd
  let _ : NeZero (k n) := ⟨hkn⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero (m n) := ⟨Nat.ne_of_gt hmn⟩
  have hmz : m n ≤ ⌊α*n⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right hba.le (Nat.cast_nonneg _))
  have hnr : m n+r ≤ n := by
    rw [← add_div, div_lt_iff₀ (show 0 < (n : ℝ) by positivity), one_mul] at hn'
    exact_mod_cast hn'.le
  exact lt_of_pow_lt_pow_left₀ _ (div_nonneg (discrete_nonneg _) (Real.sqrt_nonneg _))
    (lt_of_lt_of_le hbnd (block_estimate hmz hnr hr))

theorem factorial_rate (hr : 2 ≤ r) :
    Real.sqrt (r / Real.exp 1) ≤
      (r.factorial : ℝ)^((↑(2*r-2 : ℕ) : ℝ)⁻¹) := by
  have hp : 2*r-2 ≠ 0 := by omega
  have he : ((r : ℝ)/Real.exp 1)^r ≤ r.factorial := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (r.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp r (Nat.cast_nonneg r) r)
  apply le_of_pow_le_pow_left₀ hp (by positivity)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hp,
    show 2*r-2 = 2*(r-1) by omega, pow_mul, Real.sq_sqrt (by positivity)]
  by_cases h : 1 ≤ (r : ℝ)/Real.exp 1
  · exact le_trans (pow_le_pow_right₀ h (by omega : r-1 ≤ r)) he
  · exact le_trans (pow_le_one₀ (by positivity) (le_of_not_ge h))
      (by exact_mod_cast Nat.factorial_pos r)

theorem polynomial_growth {γ α : ℝ} (hg : 0 < γ) (ha : 0 < α) :
    let r := ⌈γ⌉₊ + 1
    liminfGe (fun n => discrete ⌊(n : ℝ)^γ⌋₊ n ⌊α*n⌋₊ / Real.sqrt n)
      ((r.factorial : ℝ)^((↑(2*r-2 : ℕ) : ℝ)⁻¹)) ∧
    Real.sqrt (r / Real.exp 1) ≤
      (r.factorial : ℝ)^((↑(2*r-2 : ℕ) : ℝ)⁻¹) := by
  let r := ⌈γ⌉₊ + 1
  have hp : 0 < ⌈γ⌉₊ := Nat.ceil_pos.mpr hg
  have hr : 2 ≤ r := by unfold r; omega
  refine ⟨block_limit _ ?_ hr ?_ ha, factorial_rate hr⟩
  · have ht := (tendsto_nat_floor_atTop (α := ℝ)).comp
      ((tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop)
    exact (ht.eventually (eventually_ge_atTop 1)).mono (fun _ h => Nat.ne_of_gt h)
  · have hγ : (↑(r-2 : ℕ) : ℝ) < γ := by
      rw [Nat.cast_sub hr]
      unfold r
      push_cast
      linarith [Nat.ceil_lt_add_one hg.le]
    have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hw := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      ((tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop)
    have ht := hz.div hw one_ne_zero
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [Pi.div_apply, Function.comp_apply, neg_sub, Real.rpow_sub hn', Real.rpow_natCast]
    rw [div_div_div_cancel_right₀ (show (n : ℝ)^γ ≠ 0 by positivity)]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
