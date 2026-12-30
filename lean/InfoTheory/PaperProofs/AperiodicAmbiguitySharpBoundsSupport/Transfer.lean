module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Discretize

/-! Continuum limits for fixed and growing family sizes, using a common
finite inequality with an independently varying diagonal term. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Filter Finset
open scoped Topology

variable {α c : ℝ} {r n K Z : ℕ}

def T (w : Fin Z → ℝ) (n p d : ℕ) :=
  weighted w n (fun m => (((m-d : ℕ) : ℝ)/n)^p)

theorem T_eq (w : Fin Z → ℝ) (hn : 0 < (n : ℝ)) :
    weighted w n (fun m => m) = n * T w n 1 0 := by
  simp only [T, weighted, Nat.sub_zero, pow_one, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp

theorem T_lower {w : Fin Z → ℝ} (hw : ∀ a, 0 ≤ w a) (hn : 0 < (n : ℝ)) :
    (n : ℝ)^r * (r.factorial * T w n r r) ≤ weighted w n (P r) := by
  simp only [T, weighted, mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  let m := overlap n a b
  have h : (r.factorial : ℝ) * ((m-r : ℕ) : ℝ)^r ≤ P r m := by
    apply le_trans _ (factorial_lower r m)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast le_trans (Nat.pow_le_pow_left (by omega : m-r ≤ m+1-r) r)
      (Nat.pow_sub_le_descFactorial m r)
  exact le_trans (le_of_eq (by dsimp [m]; rw [div_pow]; field_simp))
    (mul_le_mul_of_nonneg_left h (mul_nonneg (hw a) (hw b)))

def finiteBound (K n Z r : ℕ) (d F : ℝ) :=
  ∀ w : Fin Z → ℝ, (∀ i, 0 ≤ w i) →
    0 < K * weighted w n (fun m => m) - n * squares w →
    (K * weighted w n (P r) - d * K * (n : ℝ)^(r+1) * squares w) /
      (K * weighted w n (fun m => m) - n * squares w) ≤ F

theorem transfer_step {F d t : ℝ} (hb : finiteBound K n ⌊α*n⌋₊ r d F)
    (hr : 2 ≤ r) (hn : 0 < (n : ℝ)) (hk : 1 ≤ (K : ℝ)) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (w : Weight α) (hj : energyW w / n < T (massAt w n) n 1 0)
    (hs : t * T (massAt w n) n 1 0 <
      r.factorial * T (massAt w n) n r r - d * energyW w) :
    t < F / (n : ℝ)^(r-1) := by
  let u := massAt w n
  have hk' : 0 < (K : ℝ) := by linarith
  have hw : 0 ≤ squares u := sum_nonneg fun _ _ => sq_nonneg _
  have he : n * squares u ≤ energyW w := energy_bound w n hn
  have hj' : energyW w < weighted u n (fun m => m) := by
    rw [T_eq _ hn, mul_comm]
    exact (div_lt_iff₀ hn).mp hj
  have hpos : 0 < K * weighted u n (fun m => m) - n * squares u := by
    apply sub_pos.mpr
    exact (he.trans_lt hj').trans_le (le_mul_of_one_le_left
      (le_trans (mul_nonneg hn.le hw) (he.trans hj'.le)) hk)
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_lt_of_le _ (hb u (mass_nonneg _ _) hpos)
  rw [lt_div_iff₀ hpos]
  calc
    _ ≤ t * n^(r-1) * (K * weighted u n (fun m => m)) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hn.le hw)) (by positivity)
    _ = K * (n : ℝ)^r * (t * T u n 1 0) := by
      rw [T_eq _ hn, show (n : ℝ)^r = (n : ℝ)^(r-1)*n by
        rw [← pow_succ, show r-1+1=r by omega]]
      ring
    _ < K * (n : ℝ)^r * (r.factorial * T u n r r - d * energyW w) :=
      mul_lt_mul_of_pos_left hs (by positivity)
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left
        (T_lower (r := r) (mass_nonneg w n) hn) hk'.le
      have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ K*(n : ℝ)^r*d by positivity)
      rw [pow_succ]
      dsimp [u] at *
      linarith only [h₁,h₂]

theorem transfer (ha : 0 < α) (ha' : α ≤ 1) (hr : 2 ≤ r)
    (k : ℕ → ℕ) (d F : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, 1 ≤ k n ∧ 0 ≤ d n ∧ 0 ≤ F n ∧
      finiteBound (k n) n ⌊α*n⌋₊ r (d n) (F n))
    (hd : Tendsto d atTop (𝓝 c⁻¹)) :
    liminfGe (fun n => F n / (n : ℝ)^(r-1)) (variational r c α) := by
  intro t ht
  by_cases ht0 : t < 0
  · filter_upwards [he] with n h
    exact lt_of_lt_of_le ht0 (div_nonneg h.2.2.1 (by positivity))
  let _ : Nonempty (Weight α) := weight_exists ha
  obtain ⟨w,hw⟩ := exists_lt_of_lt_ciSup (f := fun w : Weight α => functional r c w) ht
  have hs := (lt_div_iff₀ (J_pos w 1 ha')).mp hw
  have h₁ := approx_limit w 1 0 ha'
  have h₂ := approx_limit w r r ha'
  have hz : Tendsto (fun n : ℕ => energyW w / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [he, eventually_ge_atTop 1, hz.eventually_lt h₁ (J_pos _ _ ha'),
    ((tendsto_const_nhds (x := t)).mul h₁).eventually_lt
      (((tendsto_const_nhds (x := (r.factorial : ℝ))).mul h₂).sub
        (hd.mul (tendsto_const_nhds (x := energyW w)))) hs] with n hn hn' hj h'
  exact transfer_step hn.2.2.2 hr (by positivity) (by exact_mod_cast hn.1)
    hn.2.1 (le_of_not_gt ht0) w hj h'

theorem general_discrete (ha : 0 < α) (ha' : α ≤ 1) (hr : 2 ≤ r)
    (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hd : Tendsto (fun n : ℕ => (n : ℝ)^(r-2) / k n) atTop (𝓝 c⁻¹)) :
    liminfGe (fun n => discrete (k n) n ⌊α*n⌋₊ ^ (2*r-2) / (n : ℝ)^(r-1))
      (variational r c α) := by
  apply transfer ha ha' hr k _ _ _ hd
  filter_upwards [hk, eventually_ge_atTop 1] with n hkn hn
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero (k n) := ⟨by omega⟩
  refine ⟨hkn, by positivity, pow_nonneg (discrete_nonneg _) _, ?_⟩
  intro w hw hw'
  have hk' : (k n : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hk', ← pow_add, show r-2+(r+1) = 2*r-1 by omega,
    discrete, dite_eq_right (NeZero.ne n)]
  exact finite_aperiodic (Or.inl (le_refl _)) hr hw hw'

theorem fixed_K [NeZero K] (ha : 0 < α) (ha' : α ≤ 1) :
    liminfGe (fun n => discrete K n ⌊α*n⌋₊ ^ 2 / n) (variational 2 K α) := by
  have hh := general_discrete (c := K) ha ha' (le_refl 2) (fun _ => K)
    (Eventually.of_forall (fun _ => Nat.pos_of_ne_zero (NeZero.ne K)))
    (by simp)
  simpa using hh

theorem critical_growth (ha : 0 < α) (ha' : α ≤ 1) (hr : 3 ≤ r) (hc : 0 < c) :
    liminfGe (fun n => discrete ⌊c*(n : ℝ)^(r-2)⌋₊ n ⌊α*n⌋₊ ^ (2*r-2) /
      (n : ℝ)^(r-1)) (variational r c α) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(r-2)) atTop atTop :=
    (tendsto_pow_atTop (by omega : r-2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hf := (tendsto_nat_floor_mul_div_atTop hc.le).comp ht
  apply general_discrete ha ha' (by omega)
  · exact (tendsto_nat_floor_atTop.comp (ht.const_mul_atTop hc)).eventually (eventually_ge_atTop 1)
  · simpa only [Function.comp_apply, inv_div] using hf.inv₀ hc.ne'

theorem transfer_oversampled [NeZero K] (ha : 0 < α) (ha' : α ≤ 1)
    {D : ℕ → Set Circle}
    (hD : ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, ∃ _ : NeZero q, 2*n ≤ q ∧ domain q ⊆ D n) :
    liminfGe (fun n => dopplerTheta K n ⌊α*n⌋₊ (D n) ^ 2 / n)
      (variational 2 (3/2*K) α) := by
  let d := fun n : ℕ => (2+(1/(n : ℝ))^2)/(3*K)
  have hk : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hd : Tendsto d atTop (𝓝 ((3/2*(K : ℝ))⁻¹)) := by
    have hh := ((tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)).div_const (3*K)
    convert hh using 2
    norm_num
    field_simp
  have hh := transfer ha ha' (le_refl 2) (fun _ => K) d
    (fun n => dopplerTheta K n ⌊α*n⌋₊ (D n)^2) (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      let _ : NeZero n := ⟨by omega⟩
      obtain ⟨q,hq,hqn,hqd⟩ := hD n hn
      refine ⟨Nat.pos_of_ne_zero (NeZero.ne K), by unfold d; positivity, sq_nonneg _, ?_⟩
      intro w hw hw'
      have h := doppler_converse (r := 2) (by decide) (Or.inl (le_refl _))
        (by omega : 2*(n-1)<q) hqd hw hw'
      have he : d n * K * (n : ℝ)^(2+1) = (2*(n : ℝ)^3+n)/3 := by
        unfold d
        field_simp
      rw [he]
      norm_num [fourth_count] at h ⊢
      exact h) hd
  simpa using hh

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
