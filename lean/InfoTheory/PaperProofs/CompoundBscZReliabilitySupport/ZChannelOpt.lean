import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ScalarEstimates
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section III.A: Optimizing the Z-Channel Gallager Function

Formalizes Section III.A of `main.tex`:
- Exact formula for `E_0(w, ρ; Z_b)` and its unique maximizer `w_ρ` for `ρ > 0`
- Optimizer interval `1 / (2√2) ≤ 1/e ≤ w_ρ ≤ 1/2` for `0 < ρ ≤ 1`
- Strict concavity of `A(ρ) = max_w E_0(w, ρ; Z_b)` for `ρ > 0`
- Z-channel capacity `C_Z` closed form and `A'(0+) = C_Z`
- Endpoint values and derivatives: `A(0) = 0`, `w_1 = 1/2`, `A(1) = a`,
  `A'(1) = t_Z`, and `0 < t_Z < C_Z`, `t_Z < a`
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Filter Topology

/-! ### Helper: Strict Concavity from Strictly Decreasing Derivative -/

lemma strictConcaveOn_of_deriv_strictAnti_aux {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hcont : ContinuousOn f s)
    (hderiv : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (hanti : StrictAntiOn f' (interior s)) :
    StrictConcaveOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  wlog hlt : x < y generalizing x y a b
  · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    have := this hy hx hxy.symm hb ha (by linarith) hyx
    simpa only [smul_eq_mul, add_comm] using this
  simp only [smul_eq_mul]
  set z := a * x + b * y
  have hzx : z - x = b * (y - x) := by
    dsimp only [z]
    calc a * x + b * y - x = (a + b - 1) * x + b * (y - x) := by ring
      _ = b * (y - x) := by rw [hab]; ring
  have hyz : y - z = a * (y - x) := by
    dsimp only [z]
    calc y - (a * x + b * y) = (1 - a - b) * y + a * (y - x) := by ring
      _ = a * (y - x) := by rw [sub_sub, hab]; ring
  have hxz : x < z := by linarith [mul_pos hb (sub_pos.mpr hlt)]
  have hzy : z < y := by linarith [mul_pos ha (sub_pos.mpr hlt)]
  have hz_mem : z ∈ s := by simpa only [smul_eq_mul] using hs hx hy ha.le hb.le hab
  have hIcc_xz : Set.Icc x z ⊆ s := hs.ordConnected.out hx hz_mem
  have hIcc_zy : Set.Icc z y ⊆ s := hs.ordConnected.out hz_mem hy
  have hIoo_xy : Set.Ioo x y ⊆ interior s :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans (hs.ordConnected.out hx hy)) isOpen_Ioo
  have hIoo_xz : Set.Ioo x z ⊆ interior s := fun t ht => hIoo_xy ⟨ht.1, lt_trans ht.2 hzy⟩
  have hIoo_zy : Set.Ioo z y ⊆ interior s := fun t ht => hIoo_xy ⟨lt_trans hxz ht.1, ht.2⟩
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hxz
    (hcont.mono hIcc_xz) (fun t ht => hderiv t (hIoo_xz ht))
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hzy
    (hcont.mono hIcc_zy) (fun t ht => hderiv t (hIoo_zy ht))
  have hc₁₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hanti_c : f' c₂ < f' c₁ := hanti (hIoo_xz hc₁) (hIoo_zy hc₂) hc₁₂
  rw [hslope₁, hslope₂, hzx, hyz, div_lt_div_iff₀ (by positivity) (by positivity)] at hanti_c
  have hcancel : (f y - f z) * b < (f z - f x) * a := by
    have hdiff_pos : 0 < y - x := sub_pos.mpr hlt
    have hmul : ((f y - f z) * b) * (y - x) < ((f z - f x) * a) * (y - x) := by linarith
    exact lt_of_mul_lt_mul_right hmul hdiff_pos.le
  have hlin : f z - (a * f x + b * f y) = (f z - f x) * a - (f y - f z) * b := by
    calc f z - (a * f x + b * f y) = (1 - a - b) * f z + (f z - f x) * a - (f y - f z) * b := by ring
      _ = (f z - f x) * a - (f y - f z) * b := by rw [sub_sub, hab]; ring
  linarith

private lemma bernoulli_rpow {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    1 + p * x ≤ (1 + x) ^ p := by
  let g : ℝ → ℝ := fun t => (1 + t) ^ p - (1 + p * t)
  have hg_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (p * ((1 + t) ^ (p - 1) - 1)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    have hpow : HasDerivAt (fun s : ℝ => (1 + s) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      have := hlin.rpow_const (Or.inl h1t.ne') (p := p)
      convert this using 1; ring
    have haff : HasDerivAt (fun s : ℝ => 1 + p * s) p t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul p)
      convert this using 1; ring
    convert hpow.fun_sub haff using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht; exact (hg_d t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      exact (hg_d t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hg_d t ht.le).deriv]
      have hge1 : 1 ≤ (1 + t) ^ (p - 1) :=
        Real.one_le_rpow (by linarith [Set.mem_Ioi.mp ht]) (by linarith)
      nlinarith
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simp only [g, add_zero, Real.one_rpow, mul_zero, sub_self] at h0
  linarith

/-! ### Explicit Z-Channel Gallager Sum and Optimizer -/

lemma E0_zChannel_eq {b w ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρ : 0 ≤ ρ) :
    E0 w ρ (zChannel b) =
      -Real.log ((1 - (1 - b ^ (1 / (1 + ρ))) * w) ^ (1 + ρ) + (1 - b) * w ^ (1 + ρ)) := by
  unfold E0
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [inputProb, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  have hβ_pos : 0 < 1 + ρ := by linarith
  have hα_pos : 0 < 1 / (1 + ρ) := by positivity
  rw [Real.one_rpow, Real.zero_rpow hα_pos.ne', mul_zero, zero_add, mul_one]
  have hterm0 : 1 - w + w * b ^ (1 / (1 + ρ)) = 1 - (1 - b ^ (1 / (1 + ρ))) * w := by ring
  have h1b_nonneg : 0 ≤ 1 - b := by linarith
  have hterm1 : (w * (1 - b) ^ (1 / (1 + ρ))) ^ (1 + ρ) = (1 - b) * w ^ (1 + ρ) := by
    rw [Real.mul_rpow hw0 (Real.rpow_nonneg h1b_nonneg _), ← Real.rpow_mul h1b_nonneg,
      one_div_mul_cancel hβ_pos.ne', Real.rpow_one, mul_comm]
  rw [hterm0, hterm1]

/-- Auxiliary parameter `K(ρ) = ((1 - b^{1/(1+ρ)}) / (1 - b))^{1/ρ}`. -/
def K_Z (b ρ : ℝ) : ℝ :=
  ((1 - b ^ (1 / (1 + ρ))) / (1 - b)) ^ (1 / ρ)

/-- Z-channel Gallager maximizer `w_ρ = K / (1 + (1 - s) K)`. -/
def w_Z (b ρ : ℝ) : ℝ :=
  let s := b ^ (1 / (1 + ρ))
  K_Z b ρ / (1 + (1 - s) * K_Z b ρ)

/-- Closed-form Z-channel Gallager maximum `A_closed(ρ) = ρ ln(1 + (1 - s) K)`. -/
def A_closed (b ρ : ℝ) : ℝ :=
  let s := b ^ (1 / (1 + ρ))
  ρ * Real.log (1 + (1 - s) * K_Z b ρ)

lemma s_bounds {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) :
    0 < b ^ (1 / (1 + ρ)) ∧ b < b ^ (1 / (1 + ρ)) ∧ b ^ (1 / (1 + ρ)) < 1 := by
  have hα0 : 0 < 1 / (1 + ρ) := by positivity
  have hα1 : 1 / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨Real.rpow_pos_of_pos hb0 _, ?_, Real.rpow_lt_one hb0.le hb1 hα0⟩
  calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
    _ < b ^ (1 / (1 + ρ)) := Real.rpow_lt_rpow_of_exponent_gt hb0 hb1 hα1

lemma K_Z_bounds {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) :
    0 < K_Z b ρ ∧ K_Z b ρ < 1 := by
  obtain ⟨_, hbs, hs1⟩ := s_bounds hb0 hb1 hρ
  have hratio0 : 0 < (1 - b ^ (1 / (1 + ρ))) / (1 - b) :=
    div_pos (by linarith) (by linarith)
  have hratio1 : (1 - b ^ (1 / (1 + ρ))) / (1 - b) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact ⟨Real.rpow_pos_of_pos hratio0 _, Real.rpow_lt_one hratio0.le hratio1 (by positivity)⟩

lemma w_Z_bounds_unit {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) :
    0 < w_Z b ρ ∧ w_Z b ρ < 1 := by
  obtain ⟨hs0, _, hs1⟩ := s_bounds hb0 hb1 hρ
  obtain ⟨hK0, hK1⟩ := K_Z_bounds hb0 hb1 hρ
  unfold w_Z
  have hden : 0 < 1 + (1 - b ^ (1 / (1 + ρ))) * K_Z b ρ := by nlinarith
  refine ⟨div_pos hK0 hden, ?_⟩
  rw [div_lt_one hden]
  nlinarith

lemma E0_zChannel_at_w_Z {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) :
    E0 (w_Z b ρ) ρ (zChannel b) = A_closed b ρ := by
  obtain ⟨hw0, hw1⟩ := w_Z_bounds_unit hb0 hb1 hρ
  rw [E0_zChannel_eq hb0 hb1 hw0.le hw1.le hρ.le]
  set s := b ^ (1 / (1 + ρ))
  set K := K_Z b ρ
  obtain ⟨hs0, hbs, hs1⟩ := s_bounds hb0 hb1 hρ
  obtain ⟨hK0, hK1⟩ := K_Z_bounds hb0 hb1 hρ
  have hden : 0 < 1 + (1 - s) * K := by nlinarith
  have h1_sub : 1 - (1 - s) * w_Z b ρ = (1 + (1 - s) * K)⁻¹ := by
    change 1 - (1 - s) * (K / (1 + (1 - s) * K)) = (1 + (1 - s) * K)⁻¹
    field_simp [hden.ne']; ring
  have hK_pow : (1 - b) * K ^ ρ = 1 - s := by
    change (1 - b) * (((1 - s) / (1 - b)) ^ (1 / ρ)) ^ ρ = 1 - s
    rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)), one_div_mul_cancel hρ.ne',
      Real.rpow_one]
    field_simp [show 1 - b ≠ 0 by linarith]
  have hsum : (1 - (1 - s) * w_Z b ρ) ^ (1 + ρ) + (1 - b) * (w_Z b ρ) ^ (1 + ρ) =
      (1 + (1 - s) * K) ^ (-ρ) := by
    rw [h1_sub]
    have hw_eq : w_Z b ρ = K * (1 + (1 - s) * K)⁻¹ := by
      change K / (1 + (1 - s) * K) = K * (1 + (1 - s) * K)⁻¹
      ring
    rw [hw_eq, Real.mul_rpow hK0.le (inv_nonneg.mpr hden.le)]
    have hK_split : K ^ (1 + ρ) = K * K ^ ρ := by
      rw [Real.rpow_add hK0, Real.rpow_one]
    rw [hK_split]
    have hfactor : ((1 + (1 - s) * K)⁻¹) ^ (1 + ρ) +
        (1 - b) * (K * K ^ ρ * ((1 + (1 - s) * K)⁻¹) ^ (1 + ρ)) =
        (1 + (1 - b) * K ^ ρ * K) * ((1 + (1 - s) * K)⁻¹) ^ (1 + ρ) := by ring
    rw [hfactor, hK_pow, Real.inv_rpow hden.le, ← Real.rpow_neg hden.le]
    have h1 : (1 + (1 - s) * K) ^ (1 : ℝ) * (1 + (1 - s) * K) ^ (-(1 + ρ)) =
        (1 + (1 - s) * K) ^ (-ρ) := by
      rw [← Real.rpow_add hden]; congr 1; ring
    rw [Real.rpow_one] at h1
    exact h1
  rw [hsum, Real.log_rpow hden]
  unfold A_closed; ring

lemma E0_zChannel_le_A_closed {b w ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρ : 0 < ρ) :
    E0 w ρ (zChannel b) ≤ A_closed b ρ := by
  rw [← E0_zChannel_at_w_Z hb0 hb1 hρ]
  obtain ⟨hwZ0, hwZ1⟩ := w_Z_bounds_unit hb0 hb1 hρ
  rw [E0_zChannel_eq hb0 hb1 hw0 hw1 hρ.le, E0_zChannel_eq hb0 hb1 hwZ0.le hwZ1.le hρ.le]
  set s := b ^ (1 / (1 + ρ))
  obtain ⟨hs0, hbs, hs1⟩ := s_bounds hb0 hb1 hρ
  let g : ℝ → ℝ := fun u => (1 - (1 - s) * u) ^ (1 + ρ) + (1 - b) * u ^ (1 + ρ)
  have hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u := by
    intro u hu
    have h1 : 0 < 1 - (1 - s) * u := by nlinarith [hu.1, hu.2]
    have h2 : 0 ≤ (1 - b) * u ^ (1 + ρ) := mul_nonneg (by linarith) (Real.rpow_nonneg hu.1 _)
    linarith [Real.rpow_pos_of_pos h1 (1 + ρ)]
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((1 + ρ) * (-(1 - s) * (1 - (1 - s) * u) ^ ρ + (1 - b) * u ^ ρ)) u := by
    intro u hu
    have h1 : 0 < 1 - (1 - s) * u := by nlinarith [hu.1, hu.2]
    have hlin : HasDerivAt (fun x => 1 - (1 - s) * x) (-(1 - s)) u := by
      have := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul (1 - s))
      convert this using 1; ring
    have hd1 : HasDerivAt (fun x => (1 - (1 - s) * x) ^ (1 + ρ))
        ((1 + ρ) * (1 - (1 - s) * u) ^ ρ * (-(1 - s))) u := by
      have := hlin.rpow_const (Or.inl h1.ne') (p := 1 + ρ)
      convert this using 1; ring
    have hd2 : HasDerivAt (fun x => (1 - b) * x ^ (1 + ρ))
        ((1 - b) * ((1 + ρ) * u ^ ρ)) u := by
      have := ((hasDerivAt_id' u).rpow_const (Or.inl hu.1.ne') (p := 1 + ρ)).const_mul (1 - b)
      convert this using 1; ring
    convert hd1.fun_add hd2 using 1; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro u hu
    have h1 : 0 < 1 - (1 - s) * u := by nlinarith [hu.1, hu.2]
    have hc1 : ContinuousAt (fun x => (1 - (1 - s) * x) ^ (1 + ρ)) u :=
      ContinuousAt.rpow_const
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (Or.inl h1.ne')
    have hc2 : ContinuousAt (fun x => (1 - b) * x ^ (1 + ρ)) u :=
      continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inr (by linarith)))
    exact (hc1.add hc2).continuousWithinAt
  have hderiv_sign : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (u ≤ w_Z b ρ → -(1 - s) * (1 - (1 - s) * u) ^ ρ + (1 - b) * u ^ ρ ≤ 0) ∧
      (w_Z b ρ ≤ u → 0 ≤ -(1 - s) * (1 - (1 - s) * u) ^ ρ + (1 - b) * u ^ ρ) := by
    intro u hu
    have hK_pow : (1 - b) * (K_Z b ρ) ^ ρ = 1 - s := by
      change (1 - b) * (((1 - s) / (1 - b)) ^ (1 / ρ)) ^ ρ = 1 - s
      rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)), one_div_mul_cancel hρ.ne',
        Real.rpow_one]
      field_simp [show 1 - b ≠ 0 by linarith]
    have hden_Z : 0 < 1 + (1 - s) * K_Z b ρ := by nlinarith [K_Z_bounds hb0 hb1 hρ]
    have h1_sub_Z : 1 - (1 - s) * w_Z b ρ = (1 + (1 - s) * K_Z b ρ)⁻¹ := by
      change 1 - (1 - s) * (K_Z b ρ / (1 + (1 - s) * K_Z b ρ)) = (1 + (1 - s) * K_Z b ρ)⁻¹
      field_simp [hden_Z.ne']; ring
    have hratio_Z : w_Z b ρ / (1 - (1 - s) * w_Z b ρ) = K_Z b ρ := by
      rw [h1_sub_Z, div_inv_eq_mul]
      change K_Z b ρ / (1 + (1 - s) * K_Z b ρ) * (1 + (1 - s) * K_Z b ρ) = K_Z b ρ
      exact div_mul_cancel₀ _ hden_Z.ne'
    have h1u : 0 < 1 - (1 - s) * u := by nlinarith [hu.1, hu.2]
    have h1Z : 0 < 1 - (1 - s) * w_Z b ρ := by nlinarith [hwZ0, hwZ1]
    constructor
    · intro hle
      have hrat : u / (1 - (1 - s) * u) ≤ K_Z b ρ := by
        rw [← hratio_Z, div_le_div_iff₀ h1u h1Z]
        nlinarith
      have hrpow : (u / (1 - (1 - s) * u)) ^ ρ ≤ (K_Z b ρ) ^ ρ :=
        Real.rpow_le_rpow (div_nonneg hu.1.le h1u.le) hrat hρ.le
      rw [Real.div_rpow hu.1.le h1u.le, div_le_iff₀ (Real.rpow_pos_of_pos h1u ρ)] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow (by linarith : 0 ≤ 1 - b)
      have : (1 - b) * ((K_Z b ρ) ^ ρ * (1 - (1 - s) * u) ^ ρ) = (1 - s) * (1 - (1 - s) * u) ^ ρ := by
        calc (1 - b) * ((K_Z b ρ) ^ ρ * (1 - (1 - s) * u) ^ ρ)
            = ((1 - b) * (K_Z b ρ) ^ ρ) * (1 - (1 - s) * u) ^ ρ := by ring
          _ = (1 - s) * (1 - (1 - s) * u) ^ ρ := by rw [hK_pow]
      linarith
    · intro hge
      have hrat : K_Z b ρ ≤ u / (1 - (1 - s) * u) := by
        rw [← hratio_Z, div_le_div_iff₀ h1Z h1u]
        nlinarith
      have hrpow : (K_Z b ρ) ^ ρ ≤ (u / (1 - (1 - s) * u)) ^ ρ :=
        Real.rpow_le_rpow (K_Z_bounds hb0 hb1 hρ).1.le hrat hρ.le
      rw [Real.div_rpow hu.1.le h1u.le, le_div_iff₀ (Real.rpow_pos_of_pos h1u ρ)] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow (by linarith : 0 ≤ 1 - b)
      have : (1 - b) * ((K_Z b ρ) ^ ρ * (1 - (1 - s) * u) ^ ρ) = (1 - s) * (1 - (1 - s) * u) ^ ρ := by
        calc (1 - b) * ((K_Z b ρ) ^ ρ * (1 - (1 - s) * u) ^ ρ)
            = ((1 - b) * (K_Z b ρ) ^ ρ) * (1 - (1 - s) * u) ^ ρ := by ring
          _ = (1 - s) * (1 - (1 - s) * u) ^ ρ := by rw [hK_pow]
      linarith
  have hg_le : g (w_Z b ρ) ≤ g w := by
    rcases le_total w (w_Z b ρ) with hle | hge
    · have hanti : AntitoneOn g (Set.Icc 0 (w_Z b ρ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (w_Z b ρ))
        · exact hg_cont.mono (Set.Icc_subset_Icc_right hwZ1.le)
        · intro u hu
          rw [interior_Icc] at hu
          exact (hg_deriv u ⟨hu.1, lt_trans hu.2 hwZ1⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hg_deriv u ⟨hu.1, lt_trans hu.2 hwZ1⟩).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
            ((hderiv_sign u ⟨hu.1, lt_trans hu.2 hwZ1⟩).1 hu.2.le)
      exact hanti ⟨hw0, hle⟩ ⟨hwZ0.le, le_refl _⟩ hle
    · have hmono : MonotoneOn g (Set.Icc (w_Z b ρ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (w_Z b ρ) 1)
        · exact hg_cont.mono (Set.Icc_subset_Icc_left hwZ0.le)
        · intro u hu
          rw [interior_Icc] at hu
          exact (hg_deriv u ⟨lt_trans hwZ0 hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hg_deriv u ⟨lt_trans hwZ0 hu.1, hu.2⟩).deriv]
          exact mul_nonneg (by linarith)
            ((hderiv_sign u ⟨lt_trans hwZ0 hu.1, hu.2⟩).2 hu.1.le)
      exact hmono ⟨le_refl _, hwZ1.le⟩ ⟨hge, hw1⟩ hge
  have hlog := Real.log_le_log (hg_pos (w_Z b ρ) ⟨hwZ0.le, hwZ1.le⟩) hg_le
  linarith

lemma A_func_eq_A_closed {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) :
    A_func b ρ = A_closed b ρ := by
  unfold A_func
  apply le_antisymm
  · apply csSup_le
    · exact ⟨E0 (w_Z b ρ) ρ (zChannel b), w_Z b ρ,
        ⟨(w_Z_bounds_unit hb0 hb1 hρ).1.le, (w_Z_bounds_unit hb0 hb1 hρ).2.le⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact E0_zChannel_le_A_closed hb0 hb1 hw.1 hw.2 hρ
  · apply le_csSup
    · refine ⟨A_closed b ρ, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact E0_zChannel_le_A_closed hb0 hb1 hw.1 hw.2 hρ
    · exact ⟨w_Z b ρ, ⟨(w_Z_bounds_unit hb0 hb1 hρ).1.le, (w_Z_bounds_unit hb0 hb1 hρ).2.le⟩,
        (E0_zChannel_at_w_Z hb0 hb1 hρ).symm⟩

/-! ### Optimizer Interval `1/(2√2) ≤ w_ρ ≤ 1/2` for `0 < ρ ≤ 1` -/

lemma w_Z_mem_interval {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    1 / (2 * Real.sqrt 2) ≤ w_Z b ρ ∧ w_Z b ρ ≤ 1 / 2 := by
  set s := b ^ (1 / (1 + ρ))
  obtain ⟨hs0, hbs, hs1⟩ := s_bounds hb0 hb1 hρ0
  obtain ⟨hK0, hK1⟩ := K_Z_bounds hb0 hb1 hρ0
  obtain ⟨hw0, hw1⟩ := w_Z_bounds_unit hb0 hb1 hρ0
  have hinv_w : (w_Z b ρ)⁻¹ = 1 - s + (K_Z b ρ)⁻¹ := by
    change (K_Z b ρ / (1 + (1 - s) * K_Z b ρ))⁻¹ = 1 - s + (K_Z b ρ)⁻¹
    field_simp [hK0.ne']; ring
  have hb_eq : b = s ^ (1 + ρ) := by
    rw [← Real.rpow_mul hb0.le, one_div_mul_cancel (by linarith : 1 + ρ ≠ 0), Real.rpow_one]
  have hratio_eq : (1 - b) / (1 - s) = 1 + s * (1 - s ^ ρ) / (1 - s) := by
    rw [hb_eq, Real.rpow_add hs0, Real.rpow_one]
    field_simp [show 1 - s ≠ 0 by linarith]; ring
  have hinv_K : (K_Z b ρ)⁻¹ = (1 + s * (1 - s ^ ρ) / (1 - s)) ^ (1 / ρ) := by
    rw [← hratio_eq]
    unfold K_Z
    rw [← Real.inv_rpow (div_nonneg (by linarith) (by linarith)), inv_div]
  constructor
  · have h1_sub_sρ : 1 - s ^ ρ ≤ -ρ * Real.log s := by
      have h1 : ρ * Real.log s + 1 ≤ Real.exp (ρ * Real.log s) := Real.add_one_le_exp _
      have hsρ : s ^ ρ = Real.exp (ρ * Real.log s) := by
        rw [Real.rpow_def_of_pos hs0, mul_comm]
      linarith
    set l := -s * Real.log s / (1 - s)
    have hbase_le : 1 + s * (1 - s ^ ρ) / (1 - s) ≤ Real.exp (ρ * l) := by
      have h1 : s * (1 - s ^ ρ) / (1 - s) ≤ ρ * l := by
        have hmul := mul_le_mul_of_nonneg_left h1_sub_sρ hs0.le
        have hdiv := div_le_div_of_nonneg_right hmul (by linarith : 0 ≤ 1 - s)
        have hrew : s * (-ρ * Real.log s) / (1 - s) = ρ * l := by unfold l; ring
        linarith
      linarith [Real.add_one_le_exp (ρ * l)]
    have hinv_K_le : (K_Z b ρ)⁻¹ ≤ Real.exp l := by
      rw [hinv_K]
      have h1 := Real.rpow_le_rpow (by
        have : 0 ≤ 1 - s ^ ρ := by linarith [Real.rpow_le_one hs0.le hs1.le hρ0.le]
        have : 0 ≤ s * (1 - s ^ ρ) / (1 - s) := by positivity
        linarith) hbase_le (by positivity : (0 : ℝ) ≤ 1 / ρ)
      rw [← Real.exp_mul, mul_comm (ρ * l), ← mul_assoc, one_div_mul_cancel hρ0.ne', one_mul] at h1
      exact h1
    have hf_le_e : 1 - s + Real.exp l ≤ Real.exp 1 := by
      let fl : ℝ → ℝ := fun t => -t * Real.log t / (1 - t)
      let f : ℝ → ℝ := fun t => 1 - t + Real.exp (fl t)
      have hlog_ge : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -Real.log t ≥ 2 * (1 - t) / (1 + t) := by
        intro t ht
        set x := (1 - t) / (1 + t)
        have hx0 : 0 ≤ x := div_nonneg (by linarith [ht.2]) (by linarith [ht.1])
        have hx1 : x < 1 := by rw [div_lt_one (by linarith [ht.1])]; linarith [ht.1]
        have h1 := (log_one_add_div_one_sub_bounds hx0 hx1).1
        have hrat : (1 + x) / (1 - x) = t⁻¹ := by
          unfold x; field_simp [ht.1.ne', show 1 + t ≠ 0 by linarith [ht.1]]; ring
        rw [hrat, Real.log_inv] at h1
        have hx_eq : 2 * x = 2 * (1 - t) / (1 + t) := by dsimp only [x]; ring
        linarith
      have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt f (-1 + Real.exp (fl t) * ((-Real.log t - 1 + t) / (1 - t) ^ 2)) t := by
        intro t ht
        have h1t : 1 - t ≠ 0 := by linarith [ht.2]
        have hnum : HasDerivAt (fun x => -x * Real.log x) (-Real.log t - 1) t := by
          have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
          have := hneg.fun_mul (Real.hasDerivAt_log ht.1.ne')
          convert this using 1; field_simp [ht.1.ne']; ring
        have hden : HasDerivAt (fun x => 1 - x) (-1) t := by
          convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t) using 1; ring
        have hfl : HasDerivAt fl ((-Real.log t - 1 + t) / (1 - t) ^ 2) t := by
          convert hnum.fun_div hden h1t using 1; ring
        have := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add hfl.exp
        convert this using 1; ring
      have hf_mono : MonotoneOn f (Set.Ioo 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        · intro t ht; exact (hf_deriv t ht).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Ioo] at ht
          exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Ioo] at ht
          rw [(hf_deriv t ht).deriv]
          have hlg := hlog_ge t ht
          have h1t_pos : 0 < 1 - t := by linarith [ht.2]
          have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
          have hfl_ge : t ≤ fl t := by
            unfold fl
            rw [le_div_iff₀ h1t_pos]
            have h1 : 2 * t * (1 - t) / (1 + t) ≤ -t * Real.log t := by
              have hmul := mul_le_mul_of_nonneg_left hlg ht.1.le
              have hrew1 : t * (2 * (1 - t) / (1 + t)) = 2 * t * (1 - t) / (1 + t) := by ring
              have hrew2 : t * (-Real.log t) = -t * Real.log t := by ring
              linarith
            have h2 : t * (1 - t) ≤ 2 * t * (1 - t) / (1 + t) := by
              rw [le_div_iff₀ h1pt_pos]
              have := mul_le_mul_of_nonneg_left (by linarith [ht.2] : 1 + t ≤ 2)
                (mul_nonneg ht.1.le h1t_pos.le)
              linarith
            linarith
          have hexp_ge : 1 + t ≤ Real.exp (fl t) := by
            linarith [Real.add_one_le_exp (fl t)]
          have hderiv_ge : 1 / (1 + t) ≤ (-Real.log t - 1 + t) / (1 - t) ^ 2 := by
            rw [div_le_div_iff₀ h1pt_pos (sq_pos_of_pos h1t_pos)]
            have hmul := mul_le_mul_of_nonneg_left hlg h1pt_pos.le
            have hsimp : (1 + t) * (2 * (1 - t) / (1 + t)) = 2 * (1 - t) := by
              field_simp [h1pt_pos.ne']
            have hlg' : 2 * (1 - t) ≤ (1 + t) * (-Real.log t) := by linarith
            have hexp : (1 + t) * (-Real.log t - 1 + t) = (1 + t) * (-Real.log t) - (1 - t ^ 2) := by ring
            have hsq : (1 - t) ^ 2 = 2 * (1 - t) - (1 - t ^ 2) := by ring
            linarith
          have hprod : 1 ≤ Real.exp (fl t) * ((-Real.log t - 1 + t) / (1 - t) ^ 2) := by
            have h1 := mul_le_mul hexp_ge hderiv_ge (by positivity) (Real.exp_pos _).le
            rwa [mul_one_div_cancel h1pt_pos.ne'] at h1
          linarith
      have hfl_tendsto : Tendsto fl (𝓝[<] 1) (𝓝 1) := by
        have hderiv1 : HasDerivAt Real.log 1 1 := by
          simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
        have hslope : Tendsto (fun t : ℝ => (Real.log t - Real.log 1) / (t - 1)) (𝓝[≠] 1) (𝓝 1) := by
          rw [hasDerivAt_iff_tendsto_slope] at hderiv1
          refine hderiv1.congr fun t => ?_
          simp [slope_def_field]
        have hslope_left : Tendsto (fun t : ℝ => (Real.log t - Real.log 1) / (t - 1)) (𝓝[<] 1) (𝓝 1) :=
          hslope.mono_left (nhdsWithin_mono 1 (fun t ht => ne_of_lt (Set.mem_Iio.mp ht)))
        have hid : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hprod := hid.mul hslope_left
        rw [mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : 1 - t ≠ 0 := by linarith [Set.mem_Iio.mp ht]
        have hne' : t - 1 ≠ 0 := by linarith [Set.mem_Iio.mp ht]
        simp only [fl, Real.log_one, sub_zero]
        field_simp [hne, hne']; ring
      have hf_tendsto : Tendsto f (𝓝[<] 1) (𝓝 (Real.exp 1)) := by
        have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 0) := by
          simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
            Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝[<] 1) (𝓝 (1 - 1)))
        have h2 : Tendsto (fun t => Real.exp (fl t)) (𝓝[<] 1) (𝓝 (Real.exp 1)) :=
          (Real.continuous_exp.tendsto 1).comp hfl_tendsto
        simpa using h1.add h2
      change f s ≤ Real.exp 1
      apply ge_of_tendsto hf_tendsto
      filter_upwards [Ioo_mem_nhdsLT hs1] with t ht
      exact hf_mono ⟨hs0, hs1⟩ ⟨lt_trans hs0 ht.1, ht.2⟩ ht.1.le
    have hinv_le : (w_Z b ρ)⁻¹ ≤ 2 * Real.sqrt 2 := by
      linarith [exp_one_lt_two_sqrt_two]
    rw [one_div]
    exact (inv_le_comm₀ hw0 (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)).mp hinv_le
  · have h1_sub_sρ_ge : ρ * (1 - s) ≤ 1 - s ^ ρ := by
      have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => x ^ ρ - 1 - ρ * (x - 1)) (ρ * (t ^ (ρ - 1) - 1)) t := by
        intro t ht
        have h1 := (hasDerivAt_id' t).rpow_const (Or.inl ht.1.ne') (p := ρ)
        have h2 := ((hasDerivAt_id' t).sub_const 1).const_mul ρ
        convert (h1.sub_const 1).fun_sub h2 using 1; ring
      have hmono : MonotoneOn (fun x : ℝ => x ^ ρ - 1 - ρ * (x - 1)) (Set.Icc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · intro x _
          exact (((ContinuousAt.rpow_const continuousAt_id (Or.inr hρ0.le)).sub continuousAt_const).sub
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x hx).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x hx).deriv]
          have hge1 : 1 ≤ x ^ (ρ - 1) := by
            have hle : x ^ (1 - ρ) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
            have hpos : 0 < x ^ (1 - ρ) := Real.rpow_pos_of_pos hx.1 _
            have hinv : x ^ (ρ - 1) = (x ^ (1 - ρ))⁻¹ := by
              rw [← Real.rpow_neg hx.1.le]; congr 1; ring
            rw [hinv]
            exact (one_le_inv₀ hpos).mpr hle
          nlinarith
      have h0 := hmono ⟨hs0.le, hs1.le⟩ ⟨zero_le_one, le_refl _⟩ hs1.le
      simp only [Real.one_rpow, sub_self, mul_zero] at h0
      linarith
    have hbase_ge : 1 + ρ * s ≤ 1 + s * (1 - s ^ ρ) / (1 - s) := by
      have hmul := mul_le_mul_of_nonneg_left h1_sub_sρ_ge hs0.le
      have hdiv := div_le_div_of_nonneg_right hmul (by linarith : 0 ≤ 1 - s)
      have hsimp : s * (ρ * (1 - s)) / (1 - s) = ρ * s := by
        field_simp [show 1 - s ≠ 0 by linarith]
      linarith
    have hbern : 1 + s ≤ (1 + ρ * s) ^ (1 / ρ) := by
      have hp : 1 ≤ 1 / ρ := (one_le_div hρ0).mpr hρ1
      have h1 := bernoulli_rpow (by positivity : (0 : ℝ) ≤ ρ * s) hp
      have hsimp : 1 / ρ * (ρ * s) = s := by field_simp [hρ0.ne']
      linarith
    have hinv_K_ge : 1 + s ≤ (K_Z b ρ)⁻¹ := by
      rw [hinv_K]
      exact le_trans hbern (Real.rpow_le_rpow (by positivity) hbase_ge (by positivity))
    have hinv_ge : 2 ≤ (w_Z b ρ)⁻¹ := by linarith
    rw [one_div]
    exact (le_inv_comm₀ two_pos hw0).mp hinv_ge

/-! ### Strict Concavity of `A(ρ)` for `ρ > 0` -/

/-- Auxiliary function `D(ρ) = (1 + ρ) ln(1 - e^{-T/(1+ρ)}) - ln(1 - b)`. -/
def D_Z (b ρ : ℝ) : ℝ :=
  (1 + ρ) * Real.log (1 - Real.exp (-TParam b / (1 + ρ))) - Real.log (1 - b)

/-- Auxiliary function `k_Z(v) = (T/(2v) / sinh(T/(2v)))^2`. -/
def k_Z (b v : ℝ) : ℝ :=
  (TParam b / (2 * v) / Real.sinh (TParam b / (2 * v))) ^ 2

lemma A_closed_eq_D_Z {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) :
    A_closed b ρ = ρ * Real.log (1 + Real.exp (D_Z b ρ / ρ)) := by
  unfold A_closed D_Z K_Z
  have hT := TParam_eq_neg_log hb0
  have hexp : Real.exp (-TParam b / (1 + ρ)) = b ^ (1 / (1 + ρ)) := by
    rw [hT, neg_neg, Real.rpow_def_of_pos hb0]
    congr 1; ring
  rw [hexp]
  obtain ⟨_, hbs, hs1⟩ := s_bounds hb0 hb1 hρ
  have h1s : 0 < 1 - b ^ (1 / (1 + ρ)) := by linarith
  have h1b : 0 < 1 - b := by linarith
  have harg : Real.exp (((1 + ρ) * Real.log (1 - b ^ (1 / (1 + ρ))) - Real.log (1 - b)) / ρ) =
      (1 - b ^ (1 / (1 + ρ))) * ((1 - b ^ (1 / (1 + ρ))) / (1 - b)) ^ (1 / ρ) := by
    rw [Real.div_rpow h1s.le h1b.le, Real.rpow_def_of_pos h1s, Real.rpow_def_of_pos h1b]
    rw [← Real.exp_sub, mul_div_assoc', ← Real.exp_log h1s]
    conv_rhs => rw [← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    field_simp [hρ.ne']; ring
  rw [harg]

lemma y_lt_sinh {y : ℝ} (hy : 0 < y) : y < Real.sinh y := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x => Real.sinh x - x) (Real.cosh t - 1) t := fun t =>
    (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)
  have hmono : StrictMonoOn (fun t => Real.sinh t - t) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      have h1 : 1 < Real.cosh t := by
        rw [Real.cosh_eq, Real.exp_neg]
        have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
        have hpos : 0 < Real.exp t := Real.exp_pos t
        have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos (by linarith)
        have h2 : (Real.exp t + (Real.exp t)⁻¹) * Real.exp t = (Real.exp t) ^ 2 + 1 := by
          field_simp [hpos.ne']
        nlinarith
      linarith
  have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hy.le) hy
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

lemma sinh_div_strictMono : StrictMonoOn (fun y : ℝ => Real.sinh y / y) (Set.Ioi 0) := by
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun t => Real.sinh t / t)
      ((Real.cosh y * y - Real.sinh y) / y ^ 2) y := by
    intro y hy
    convert (Real.hasDerivAt_sinh y).fun_div (hasDerivAt_id' y) hy.ne' using 1; ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro y hy; exact (hd y hy).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(hd y hy).deriv]
    have hnum : 0 < Real.cosh y * y - Real.sinh y := by
      have hd2 : ∀ t : ℝ, HasDerivAt (fun x => Real.cosh x * x - Real.sinh x) (Real.sinh t * t) t := by
        intro t
        have := ((Real.hasDerivAt_cosh t).fun_mul (hasDerivAt_id' t)).fun_sub (Real.hasDerivAt_sinh t)
        convert this using 1; ring
      have hm : StrictMonoOn (fun t => Real.cosh t * t - Real.sinh t) (Set.Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · exact ((Real.continuous_cosh.mul continuous_id).sub Real.continuous_sinh).continuousOn
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hd2 t).deriv]
          exact mul_pos (Real.sinh_pos_iff.mpr ht) ht
      have h0 := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hy.le) hy
      simp only [mul_zero, Real.sinh_zero, sub_self] at h0
      exact h0
    exact div_pos hnum (sq_pos_of_pos hy)

lemma k_Z_bounds_and_mono {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (∀ v > 0, 0 < k_Z b v ∧ k_Z b v < 1) ∧
    StrictMonoOn (k_Z b) (Set.Ioi 0) := by
  have hT : 0 < TParam b := by unfold TParam; linarith [dParam_pos hb0 hb1]
  constructor
  · intro v hv
    unfold k_Z
    set y := TParam b / (2 * v)
    have hy : 0 < y := by positivity
    have hlt : y < Real.sinh y := y_lt_sinh hy
    have hsh : 0 < Real.sinh y := lt_trans hy hlt
    have hrat0 : 0 < y / Real.sinh y := div_pos hy hsh
    have hrat1 : y / Real.sinh y < 1 := (div_lt_one hsh).mpr hlt
    exact ⟨sq_pos_of_pos hrat0, by nlinarith⟩
  · intro v₁ hv₁ v₂ hv₂ hlt
    unfold k_Z
    set y₁ := TParam b / (2 * v₁)
    set y₂ := TParam b / (2 * v₂)
    have hy₁ : 0 < y₁ := div_pos hT (by linarith [Set.mem_Ioi.mp hv₁])
    have hy₂ : 0 < y₂ := div_pos hT (by linarith [Set.mem_Ioi.mp hv₂])
    have hy_lt : y₂ < y₁ := div_lt_div_of_pos_left hT (by linarith [Set.mem_Ioi.mp hv₁]) (by linarith)
    have hsh_lt : Real.sinh y₂ / y₂ < Real.sinh y₁ / y₁ := sinh_div_strictMono hy₂ hy₁ hy_lt
    have hsh₁ : 0 < Real.sinh y₁ := Real.sinh_pos_iff.mpr hy₁
    have hsh₂ : 0 < Real.sinh y₂ := Real.sinh_pos_iff.mpr hy₂
    have hinv_lt : y₁ / Real.sinh y₁ < y₂ / Real.sinh y₂ := by
      rw [div_lt_div_iff₀ hsh₁ hsh₂]
      rw [div_lt_div_iff₀ hy₂ hy₁] at hsh_lt
      linarith
    have hpos₁ : 0 < y₁ / Real.sinh y₁ := div_pos hy₁ hsh₁
    nlinarith

lemma D_Z_hasDerivAt {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : -1 < ρ) :
    let u := TParam b / (1 + ρ)
    HasDerivAt (D_Z b) (Real.log (1 - Real.exp (-u)) - u * Real.exp (-u) / (1 - Real.exp (-u))) ρ := by
  intro u
  have hT : 0 < TParam b := by unfold TParam; linarith [dParam_pos hb0 hb1]
  have hβ : 0 < 1 + ρ := by linarith
  have hu : 0 < u := div_pos hT hβ
  have heu : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 0 < 1 - Real.exp (-u) := by linarith
  have harg : -TParam b / (1 + ρ) = -u := by dsimp only [u]; ring
  have hd_arg : HasDerivAt (fun r => -TParam b / (1 + r)) (TParam b / (1 + ρ) ^ 2) ρ := by
    have := (hasDerivAt_const ρ (-TParam b)).fun_div
      ((hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_id' ρ)) hβ.ne'
    convert this using 1; ring
  have hd_exp : HasDerivAt (fun r => 1 - Real.exp (-TParam b / (1 + r)))
      (-Real.exp (-u) * (TParam b / (1 + ρ) ^ 2)) ρ := by
    have := (hasDerivAt_const ρ (1 : ℝ)).fun_sub hd_arg.exp
    convert this using 1
    rw [harg]; ring
  have hd_log := hd_exp.log (by rw [harg]; exact h1e.ne')
  have hd_prod := (((hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_id' ρ)).fun_mul hd_log).sub_const (Real.log (1 - b))
  have hD_eq : D_Z b = fun x => (1 + x) * Real.log (1 - Real.exp (-TParam b / (1 + x))) - Real.log (1 - b) := rfl
  rw [hD_eq]
  convert hd_prod using 1
  rw [harg]
  dsimp only [u]
  field_simp [hβ.ne', h1e.ne']
  ring

lemma D_Z_deriv_hasDerivAt {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : -1 < ρ) :
    HasDerivAt
      (fun r =>
        let u := TParam b / (1 + r)
        Real.log (1 - Real.exp (-u)) - u * Real.exp (-u) / (1 - Real.exp (-u)))
      (-k_Z b (1 + ρ) / (1 + ρ)) ρ := by
  have hT : 0 < TParam b := by unfold TParam; linarith [dParam_pos hb0 hb1]
  have hβ : 0 < 1 + ρ := by linarith
  set u := TParam b / (1 + ρ)
  have hu : 0 < u := div_pos hT hβ
  have heu : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 0 < 1 - Real.exp (-u) := by linarith
  have hd_u : HasDerivAt (fun r => TParam b / (1 + r)) (-u / (1 + ρ)) ρ := by
    have := (hasDerivAt_const ρ (TParam b)).fun_div
      ((hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_id' ρ)) hβ.ne'
    convert this using 1
    dsimp only [u]; field_simp [hβ.ne']; ring
  let ψ : ℝ → ℝ := fun x => Real.log (1 - Real.exp (-x)) - x * Real.exp (-x) / (1 - Real.exp (-x))
  have hd_ψ : HasDerivAt ψ (u * Real.exp (-u) / (1 - Real.exp (-u)) ^ 2) u := by
    have hde : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-u)) u := by
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id' u).neg
      convert hneg.exp using 1; ring
    have hd1 : HasDerivAt (fun x => Real.log (1 - Real.exp (-x))) (Real.exp (-u) / (1 - Real.exp (-u))) u := by
      have := ((hasDerivAt_const u (1 : ℝ)).fun_sub hde).log h1e.ne'
      convert this using 1; ring
    have hd2 : HasDerivAt (fun x => x * Real.exp (-x)) ((1 - u) * Real.exp (-u)) u := by
      have := (hasDerivAt_id' u).fun_mul hde
      convert this using 1; ring
    have hd3 : HasDerivAt (fun x => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
      have := (hasDerivAt_const u (1 : ℝ)).fun_sub hde
      convert this using 1; ring
    have hdq := hd2.fun_div hd3 h1e.ne'
    convert hd1.fun_sub hdq using 1
    field_simp [h1e.ne']; ring
  have hd_comp : HasDerivAt (fun r => ψ (TParam b / (1 + r)))
      ((u * Real.exp (-u) / (1 - Real.exp (-u)) ^ 2) * (-u / (1 + ρ))) ρ := by
    simpa only [Function.comp_def] using HasDerivAt.comp ρ hd_ψ hd_u
  convert hd_comp using 1
  unfold k_Z
  have hsinh : 2 * Real.sinh (u / 2) = Real.exp (u / 2) - Real.exp (-(u / 2)) := by
    rw [Real.sinh_eq]; ring
  have hsinh_sq : 4 * (Real.sinh (u / 2)) ^ 2 = Real.exp u * (1 - Real.exp (-u)) ^ 2 := by
    have h1 : 4 * (Real.sinh (u / 2)) ^ 2 = (2 * Real.sinh (u / 2)) ^ 2 := by ring
    rw [h1, hsinh]
    have he1 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : (Real.exp (-(u / 2))) ^ 2 = Real.exp (-u) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he4 : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he5 : Real.exp u * (Real.exp (-u)) ^ 2 = Real.exp (-u) := by
      calc Real.exp u * (Real.exp (-u)) ^ 2 = (Real.exp u * Real.exp (-u)) * Real.exp (-u) := by ring
        _ = Real.exp (-u) := by rw [he4, one_mul]
    nlinarith
  have hsh_ne : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hu2 : TParam b / (2 * (1 + ρ)) = u / 2 := by dsimp only [u]; field_simp [hβ.ne']
  rw [hu2]
  have he_mul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hsh_ne, hβ.ne', h1e.ne']
  nlinarith [hsinh_sq, he_mul]

lemma D_Z_zero {b : ℝ} (hb0 : 0 < b) : D_Z b 0 = 0 := by
  unfold D_Z
  rw [add_zero, one_mul, div_one, TParam_eq_neg_log hb0, neg_neg, Real.exp_log hb0, sub_self]

lemma D_Z_sub_rho_deriv_bounds {b ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) :
    let u := TParam b / (1 + ρ)
    let D' := Real.log (1 - Real.exp (-u)) - u * Real.exp (-u) / (1 - Real.exp (-u))
    0 ≤ D_Z b ρ - ρ * D' ∧ D_Z b ρ - ρ * D' ≤ ρ ^ 2 * k_Z b (1 + ρ) / (1 + ρ) := by
  intro u D'
  let D'_fn : ℝ → ℝ := fun r =>
    let ur := TParam b / (1 + r)
    Real.log (1 - Real.exp (-ur)) - ur * Real.exp (-ur) / (1 - Real.exp (-ur))
  let ψ : ℝ → ℝ := fun r => D_Z b r - r * D'_fn r
  have hψ_deriv : ∀ r ∈ Set.Icc (0 : ℝ) ρ,
      HasDerivAt ψ (r * k_Z b (1 + r) / (1 + r)) r := by
    intro r hr
    have hr1 : -1 < r := by linarith [hr.1]
    have h1 := D_Z_hasDerivAt hb0 hb1 hr1
    have h2 := (hasDerivAt_id' r).fun_mul (D_Z_deriv_hasDerivAt hb0 hb1 hr1)
    convert h1.fun_sub h2 using 1; ring
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, zero_mul, sub_zero, D_Z_zero hb0]
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 ρ) := fun r hr =>
    (hψ_deriv r hr).continuousAt.continuousWithinAt
  have hM : ∀ r ∈ Set.Ioo (0 : ℝ) ρ,
      0 ≤ r * k_Z b (1 + r) / (1 + r) ∧
      r * k_Z b (1 + r) / (1 + r) ≤ ρ * k_Z b (1 + ρ) / (1 + ρ) := by
    intro r hr
    obtain ⟨hk_b, hk_m⟩ := k_Z_bounds_and_mono hb0 hb1
    have hk_pos : 0 < k_Z b (1 + r) := (hk_b (1 + r) (by linarith [hr.1])).1
    have hk_le : k_Z b (1 + r) ≤ k_Z b (1 + ρ) :=
      (hk_m (Set.mem_Ioi.mpr (by linarith [hr.1])) (Set.mem_Ioi.mpr (by linarith)) (by linarith [hr.2])).le
    have hfrac : r / (1 + r) ≤ ρ / (1 + ρ) := by
      rw [div_le_div_iff₀ (by linarith [hr.1]) (by linarith)]
      nlinarith [hr.2]
    refine ⟨div_nonneg (mul_nonneg hr.1.le hk_pos.le) (by linarith [hr.1]), ?_⟩
    have h1 : r * k_Z b (1 + r) / (1 + r) = (r / (1 + r)) * k_Z b (1 + r) := by ring
    have h2 : ρ * k_Z b (1 + ρ) / (1 + ρ) = (ρ / (1 + ρ)) * k_Z b (1 + ρ) := by ring
    rw [h1, h2]
    exact mul_le_mul hfrac hk_le hk_pos.le (by positivity)
  constructor
  · have hmono : MonotoneOn ψ (Set.Icc 0 ρ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ) hψ_cont
      · intro r hr; rw [interior_Icc] at hr
        exact (hψ_deriv r ⟨hr.1.le, hr.2.le⟩).differentiableAt.differentiableWithinAt
      · intro r hr; rw [interior_Icc] at hr
        rw [(hψ_deriv r ⟨hr.1.le, hr.2.le⟩).deriv]
        exact (hM r hr).1
    have := hmono ⟨le_refl _, hρ.le⟩ ⟨hρ.le, le_refl _⟩ hρ.le
    rw [hψ0] at this
    exact this
  · set M := ρ * k_Z b (1 + ρ) / (1 + ρ)
    have hanti : AntitoneOn (fun r => ψ r - M * r) (Set.Icc 0 ρ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 ρ)
      · exact hψ_cont.sub (by fun_prop)
      · intro r hr; rw [interior_Icc] at hr
        exact ((hψ_deriv r ⟨hr.1.le, hr.2.le⟩).fun_sub ((hasDerivAt_id' r).const_mul M)).differentiableAt.differentiableWithinAt
      · intro r hr; rw [interior_Icc] at hr
        have hd : HasDerivAt (fun x => ψ x - M * x) (r * k_Z b (1 + r) / (1 + r) - M) r := by
          convert (hψ_deriv r ⟨hr.1.le, hr.2.le⟩).fun_sub ((hasDerivAt_id' r).const_mul M) using 1; ring
        rw [hd.deriv]
        linarith [(hM r hr).2]
    have := hanti ⟨le_refl _, hρ.le⟩ ⟨hρ.le, le_refl _⟩ hρ.le
    simp only [hψ0, mul_zero, sub_self] at this
    have hMρ : M * ρ = ρ ^ 2 * k_Z b (1 + ρ) / (1 + ρ) := by unfold M; ring
    linarith

lemma A_func_strictConcaveOn {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (A_func b) := by
  let D'_fn : ℝ → ℝ := fun r =>
    let ur := TParam b / (1 + r)
    Real.log (1 - Real.exp (-ur)) - ur * Real.exp (-ur) / (1 - Real.exp (-ur))
  let θ_fn : ℝ → ℝ := fun r => Real.exp (D_Z b r / r) / (1 + Real.exp (D_Z b r / r))
  let A'_fn : ℝ → ℝ := fun r =>
    Real.log (1 + Real.exp (D_Z b r / r)) + θ_fn r * (r * D'_fn r - D_Z b r) / r
  have hA_hasDeriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (A_closed b) (A'_fn r) r := by
    intro r hr
    have hrpos : 0 < r := hr
    have hcongr : A_closed b =ᶠ[𝓝 r] fun x => x * Real.log (1 + Real.exp (D_Z b x / x)) := by
      filter_upwards [Ioi_mem_nhds hrpos] with x hx
      exact A_closed_eq_D_Z hb0 hb1 hx
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hD : HasDerivAt (D_Z b) (D'_fn r) r := D_Z_hasDerivAt hb0 hb1 (by linarith)
    have hq : HasDerivAt (fun x => D_Z b x / x) ((D'_fn r * r - D_Z b r) / r ^ 2) r := by
      convert hD.fun_div (hasDerivAt_id' r) hrpos.ne' using 1; ring
    have h1e_pos : 0 < 1 + Real.exp (D_Z b r / r) := by positivity
    have he : HasDerivAt (fun x => 1 + Real.exp (D_Z b x / x))
        (Real.exp (D_Z b r / r) * ((D'_fn r * r - D_Z b r) / r ^ 2)) r := by
      have := (hasDerivAt_const r (1 : ℝ)).fun_add hq.exp
      convert this using 1; ring
    have hl := he.log h1e_pos.ne'
    have hprod := (hasDerivAt_id' r).fun_mul hl
    convert hprod using 1
    dsimp only [A'_fn, θ_fn]
    field_simp [hrpos.ne', h1e_pos.ne']
  have hA'_deriv_neg : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt A'_fn
        (θ_fn r * (-k_Z b (1 + r) / (1 + r) +
          (1 - θ_fn r) * (r * D'_fn r - D_Z b r) ^ 2 / r ^ 3)) r := by
    intro r hr
    have hrpos : 0 < r := hr
    have hr1 : -1 < r := by linarith
    have hD : HasDerivAt (D_Z b) (D'_fn r) r := D_Z_hasDerivAt hb0 hb1 hr1
    have hD2 : HasDerivAt D'_fn (-k_Z b (1 + r) / (1 + r)) r := D_Z_deriv_hasDerivAt hb0 hb1 hr1
    have hq : HasDerivAt (fun x => D_Z b x / x) ((r * D'_fn r - D_Z b r) / r ^ 2) r := by
      convert hD.fun_div (hasDerivAt_id' r) hrpos.ne' using 1; ring
    set E := Real.exp (D_Z b r / r)
    have hE_pos : 0 < E := Real.exp_pos _
    have h1E_pos : 0 < 1 + E := by positivity
    have hE_d : HasDerivAt (fun x => Real.exp (D_Z b x / x))
        (E * ((r * D'_fn r - D_Z b r) / r ^ 2)) r := by
      convert hq.exp using 1
    have hlog_d : HasDerivAt (fun x => Real.log (1 + Real.exp (D_Z b x / x)))
        (θ_fn r * (r * D'_fn r - D_Z b r) / r ^ 2) r := by
      have := ((hasDerivAt_const r (1 : ℝ)).fun_add hE_d).log h1E_pos.ne'
      convert this using 1
      dsimp only [θ_fn, E]; field_simp [hrpos.ne', h1E_pos.ne']; ring
    have hθ_d : HasDerivAt θ_fn
        (θ_fn r * (1 - θ_fn r) * ((r * D'_fn r - D_Z b r) / r ^ 2)) r := by
      have := hE_d.fun_div ((hasDerivAt_const r (1 : ℝ)).fun_add hE_d) h1E_pos.ne'
      convert this using 1
      dsimp only [θ_fn, E]; field_simp [hrpos.ne', h1E_pos.ne']; ring
    have hnum_d : HasDerivAt (fun x => x * D'_fn x - D_Z b x) (r * (-k_Z b (1 + r) / (1 + r))) r := by
      have := ((hasDerivAt_id' r).fun_mul hD2).fun_sub hD
      convert this using 1; ring
    have hfrac_d : HasDerivAt (fun x => (x * D'_fn x - D_Z b x) / x)
        ((-k_Z b (1 + r) / (1 + r) * r ^ 2 - (r * D'_fn r - D_Z b r)) / r ^ 2) r := by
      convert hnum_d.fun_div (hasDerivAt_id' r) hrpos.ne' using 1; ring
    have hterm2_d : HasDerivAt (fun x => θ_fn x * (x * D'_fn x - D_Z b x) / x)
        (θ_fn r * (1 - θ_fn r) * ((r * D'_fn r - D_Z b r) / r ^ 2) * ((r * D'_fn r - D_Z b r) / r) +
         θ_fn r * ((-k_Z b (1 + r) / (1 + r) * r ^ 2 - (r * D'_fn r - D_Z b r)) / r ^ 2)) r := by
      have hrew : (fun x => θ_fn x * (x * D'_fn x - D_Z b x) / x) =
          fun x => θ_fn x * ((x * D'_fn x - D_Z b x) / x) := by ext x; ring
      rw [hrew]
      exact hθ_d.fun_mul hfrac_d
    convert hlog_d.fun_add hterm2_d using 1
    field_simp [hrpos.ne']; ring
  have hA'_anti : StrictAntiOn A'_fn (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro r hr; exact (hA'_deriv_neg r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      have hrpos : 0 < r := hr
      rw [(hA'_deriv_neg r hr).deriv]
      have hθ0 : 0 < θ_fn r := div_pos (Real.exp_pos _) (by positivity)
      have hθ1 : θ_fn r < 1 := (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (D_Z b r / r)])
      obtain ⟨hlo, hhi⟩ := D_Z_sub_rho_deriv_bounds hb0 hb1 hrpos
      have hk := (k_Z_bounds_and_mono hb0 hb1).1 (1 + r) (by linarith)
      have hsq : (r * D'_fn r - D_Z b r) ^ 2 ≤ (r ^ 2 * k_Z b (1 + r) / (1 + r)) ^ 2 := by
        have h1 : 0 ≤ D_Z b r - r * D'_fn r := hlo
        have h2 : D_Z b r - r * D'_fn r ≤ r ^ 2 * k_Z b (1 + r) / (1 + r) := hhi
        nlinarith
      have hpos_term : (1 - θ_fn r) * (r * D'_fn r - D_Z b r) ^ 2 / r ^ 3 <
          k_Z b (1 + r) / (1 + r) := by
        have h1 : (r * D'_fn r - D_Z b r) ^ 2 / r ^ 3 ≤
            r * (k_Z b (1 + r)) ^ 2 / (1 + r) ^ 2 := by
          have hr3 : 0 < r ^ 3 := pow_pos hrpos 3
          have hdiv := div_le_div_of_nonneg_right hsq hr3.le
          have hsimp : (r ^ 2 * k_Z b (1 + r) / (1 + r)) ^ 2 / r ^ 3 =
              r * (k_Z b (1 + r)) ^ 2 / (1 + r) ^ 2 := by
            field_simp [hrpos.ne', (by linarith : (1 + r) ≠ 0)]
          linarith
        have h2 : r * (k_Z b (1 + r)) ^ 2 / (1 + r) ^ 2 < k_Z b (1 + r) / (1 + r) := by
          have h1r : 0 < 1 + r := by linarith
          rw [div_lt_div_iff₀ (sq_pos_of_pos h1r) h1r]
          have hlt1 : r * k_Z b (1 + r) < 1 + r := by nlinarith [hk.1, hk.2]
          have hmul := mul_lt_mul_of_pos_right hlt1 (mul_pos hk.1 h1r)
          linarith
        have h3 : (1 - θ_fn r) * (r * D'_fn r - D_Z b r) ^ 2 / r ^ 3 ≤
            (r * D'_fn r - D_Z b r) ^ 2 / r ^ 3 := by
          have : 0 ≤ (r * D'_fn r - D_Z b r) ^ 2 / r ^ 3 := div_nonneg (sq_nonneg _) (pow_pos hrpos 3).le
          rw [mul_div_assoc]
          nlinarith
        linarith
      have hbrack : -k_Z b (1 + r) / (1 + r) +
          (1 - θ_fn r) * (r * D'_fn r - D_Z b r) ^ 2 / r ^ 3 < 0 := by
        linarith [show -k_Z b (1 + r) / (1 + r) = -(k_Z b (1 + r) / (1 + r)) by ring]
      exact mul_neg_of_pos_of_neg hθ0 hbrack
  have hconc : StrictConcaveOn ℝ (Set.Ioi 0) (A_closed b) :=
    strictConcaveOn_of_deriv_strictAnti_aux (convex_Ioi 0)
      (fun r hr => (hA_hasDeriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => by rw [interior_Ioi] at hr; exact hA_hasDeriv r hr)
      (by rw [interior_Ioi]; exact hA'_anti)
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b' ha hb' hab
  have hcomb : 0 < a * x + b' * y := by
    have : a * x + b' * y ∈ Set.Ioi (0 : ℝ) := by
      simpa only [smul_eq_mul] using convex_Ioi 0 hx hy ha.le hb'.le hab
    exact this
  simp only [smul_eq_mul]
  rw [A_func_eq_A_closed hb0 hb1 hx, A_func_eq_A_closed hb0 hb1 hy,
    A_func_eq_A_closed hb0 hb1 hcomb]
  simpa only [smul_eq_mul] using hconc.2 hx hy hxy ha hb' hab

/-! ### Endpoint Values, Z-Channel Capacity `C_Z`, and Derivatives at `0` and `1` -/

/-- Z-channel capacity-achieving parameter `K_0 = b^{b/(1-b)}`. -/
def K0_Z (b : ℝ) : ℝ := b ^ (b / (1 - b))

/-- Z-channel capacity-achieving input weight `w_0 = K_0 / (1 + (1 - b) K_0)`. -/
def w0_Z (b : ℝ) : ℝ := K0_Z b / (1 + (1 - b) * K0_Z b)

lemma w0_Z_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < w0_Z b ∧ w0_Z b < 1 := by
  have hK0 : 0 < K0_Z b := Real.rpow_pos_of_pos hb0 _
  have hK1 : K0_Z b < 1 := Real.rpow_lt_one hb0.le hb1 (div_pos hb0 (by linarith))
  unfold w0_Z
  have hden : 0 < 1 + (1 - b) * K0_Z b := by nlinarith
  exact ⟨div_pos hK0 hden, (div_lt_one hden).mpr (by nlinarith)⟩

lemma I_Z_at_w0 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    I_Z b (w0_Z b) = Real.log (1 + (1 - b) * K0_Z b) := by
  have hK0 : 0 < K0_Z b := Real.rpow_pos_of_pos hb0 _
  have h1b : 0 < 1 - b := by linarith
  have hden : 0 < 1 + (1 - b) * K0_Z b := by nlinarith
  set y := (1 - b) * w0_Z b
  have hy_eq : y = (1 - b) * K0_Z b / (1 + (1 - b) * K0_Z b) := by
    dsimp only [y, w0_Z]; ring
  have h1y_eq : 1 - y = 1 / (1 + (1 - b) * K0_Z b) := by
    rw [hy_eq]; field_simp [hden.ne']; ring
  have hlogK0 : Real.log ((1 - b) * K0_Z b) = -h b / (1 - b) := by
    rw [Real.log_mul h1b.ne' hK0.ne', K0_Z, Real.log_rpow hb0, h_eq]
    field_simp [h1b.ne']; ring
  unfold I_Z
  rw [h_eq]
  change -y * Real.log y - (1 - y) * Real.log (1 - y) - w0_Z b * h b = Real.log (1 + (1 - b) * K0_Z b)
  rw [h1y_eq, hy_eq, Real.log_div (mul_pos h1b hK0).ne' hden.ne',
    Real.log_div one_ne_zero hden.ne', Real.log_one, hlogK0]
  unfold w0_Z
  field_simp [h1b.ne', hden.ne']
  ring

lemma C_Z_eq_log {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    C_Z b = Real.log (1 + (1 - b) * K0_Z b) := by
  have h1b : 0 < 1 - b := by linarith
  have hK0 : 0 < K0_Z b := Real.rpow_pos_of_pos hb0 _
  obtain ⟨hw0, hw1⟩ := w0_Z_bounds hb0 hb1
  have hlogK0 : Real.log ((1 - b) * K0_Z b) = -h b / (1 - b) := by
    rw [Real.log_mul h1b.ne' hK0.ne', K0_Z, Real.log_rpow hb0, h_eq]
    field_simp [h1b.ne']; ring
  have hIZ_deriv : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (I_Z b) ((1 - b) * Real.log ((1 - (1 - b) * w) / ((1 - b) * w)) - h b) w := by
    intro w hw
    have hy0 : 0 < (1 - b) * w := mul_pos h1b hw.1
    have hy1 : (1 - b) * w < 1 := by nlinarith [hw.2]
    have hlin : HasDerivAt (fun x => (1 - b) * x) (1 - b) w := by
      simpa using (hasDerivAt_id' w).const_mul (1 - b)
    have hh : HasDerivAt (fun x => h ((1 - b) * x))
        (Real.log ((1 - (1 - b) * w) / ((1 - b) * w)) * (1 - b)) w :=
      HasDerivAt.comp w (hasDerivAt_h hy0 hy1) hlin
    have h2 : HasDerivAt (fun x => x * h b) (h b) w := by
      simpa using (hasDerivAt_id' w).mul_const (h b)
    have hIZ_eq : I_Z b = fun x => h ((1 - b) * x) - x * h b := rfl
    rw [hIZ_eq]
    convert hh.fun_sub h2 using 1; ring
  have hIZ_le : ∀ w ∈ Set.Icc (0 : ℝ) 1, I_Z b w ≤ I_Z b (w0_Z b) := by
    intro w hw
    have hcont : ContinuousOn (I_Z b) (Set.Icc 0 1) := by
      intro x _
      exact ((continuous_h.continuousAt.comp (continuousAt_const.mul continuousAt_id)).sub
        (continuousAt_id.mul continuousAt_const)).continuousWithinAt
    have hratio_w0 : (1 - (1 - b) * w0_Z b) / ((1 - b) * w0_Z b) = ((1 - b) * K0_Z b)⁻¹ := by
      unfold w0_Z
      have hden : 1 + (1 - b) * K0_Z b ≠ 0 := by nlinarith
      field_simp [hden, h1b.ne', hK0.ne']; ring
    rcases le_total w (w0_Z b) with hle | hge
    · have hmono : MonotoneOn (I_Z b) (Set.Icc 0 (w0_Z b)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (w0_Z b))
        · exact hcont.mono (Set.Icc_subset_Icc_right hw1.le)
        · intro x hx; rw [interior_Icc] at hx
          exact (hIZ_deriv x ⟨hx.1, lt_trans hx.2 hw1⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hIZ_deriv x ⟨hx.1, lt_trans hx.2 hw1⟩).deriv]
          have h1 : ((1 - b) * K0_Z b)⁻¹ ≤ (1 - (1 - b) * x) / ((1 - b) * x) := by
            rw [← hratio_w0, div_le_div_iff₀ (mul_pos h1b hw0) (mul_pos h1b hx.1)]
            nlinarith [hx.2]
          have h2 := Real.log_le_log (inv_pos.mpr (mul_pos h1b hK0)) h1
          rw [Real.log_inv, hlogK0] at h2
          have h3 : (1 - b) * (-(-h b / (1 - b))) = h b := by field_simp [h1b.ne']
          nlinarith
      exact hmono ⟨hw.1, hle⟩ ⟨hw0.le, le_refl _⟩ hle
    · have hanti : AntitoneOn (I_Z b) (Set.Icc (w0_Z b) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (w0_Z b) 1)
        · exact hcont.mono (Set.Icc_subset_Icc_left hw0.le)
        · intro x hx; rw [interior_Icc] at hx
          exact (hIZ_deriv x ⟨lt_trans hw0 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hIZ_deriv x ⟨lt_trans hw0 hx.1, hx.2⟩).deriv]
          have h1 : (1 - (1 - b) * x) / ((1 - b) * x) ≤ ((1 - b) * K0_Z b)⁻¹ := by
            rw [← hratio_w0, div_le_div_iff₀ (mul_pos h1b (lt_trans hw0 hx.1)) (mul_pos h1b hw0)]
            nlinarith [hx.1]
          have h2 := Real.log_le_log (div_pos (by nlinarith [hx.2]) (mul_pos h1b (lt_trans hw0 hx.1))) h1
          rw [Real.log_inv, hlogK0] at h2
          have h3 : (1 - b) * (-(-h b / (1 - b))) = h b := by field_simp [h1b.ne']
          nlinarith
      exact hanti ⟨le_refl _, hw1.le⟩ ⟨hge, hw.2⟩ hge
  rw [← I_Z_at_w0 hb0 hb1]
  unfold C_Z
  apply le_antisymm
  · apply csSup_le
    · exact ⟨I_Z b (w0_Z b), w0_Z b, ⟨hw0.le, hw1.le⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩; exact hIZ_le w hw
  · apply le_csSup
    · exact ⟨I_Z b (w0_Z b), by rintro _ ⟨w, hw, rfl⟩; exact hIZ_le w hw⟩
    · exact ⟨w0_Z b, ⟨hw0.le, hw1.le⟩, rfl⟩

lemma A_func_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : A_func b 0 = 0 := by
  have hE0 : ∀ w ∈ Set.Icc (0 : ℝ) 1, E0 w 0 (zChannel b) = 0 := by
    intro w hw
    rw [E0_zChannel_eq hb0 hb1 hw.1 hw.2 (le_refl 0)]
    simp only [add_zero, div_one, Real.rpow_one]
    have : 1 - (1 - b) * w + (1 - b) * w = 1 := by ring
    rw [this, Real.log_one, neg_zero]
  unfold A_func
  have hset : {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1, val = E0 w 0 (zChannel b)} = {0} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hE0 w hw
    · rintro rfl; exact ⟨0, ⟨le_refl _, zero_le_one⟩, (hE0 0 ⟨le_refl _, zero_le_one⟩).symm⟩
  rw [hset, csSup_singleton]

lemma A_func_hasDerivWithinAt_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivWithinAt (A_func b) (C_Z b) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, C_Z_eq_log hb0 hb1]
  have hD0 : HasDerivAt (D_Z b) (Real.log ((1 - b) * K0_Z b)) 0 := by
    have h := D_Z_hasDerivAt hb0 hb1 (by norm_num : (-1 : ℝ) < 0)
    dsimp only at h
    convert h using 1
    rw [add_zero, div_one, TParam_eq_neg_log hb0, neg_neg, Real.exp_log hb0]
    unfold K0_Z
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hb0 _).ne', Real.log_rpow hb0]
    ring
  have hD_slope : Tendsto (fun ρ : ℝ => D_Z b ρ / ρ) (𝓝[>] 0) (𝓝 (Real.log ((1 - b) * K0_Z b))) := by
    rw [hasDerivAt_iff_tendsto_slope] at hD0
    have h1 := hD0.mono_left (nhdsWithin_mono 0 (fun ρ hρ => (Set.mem_Ioi.mp hρ).ne'))
    refine h1.congr fun ρ => ?_
    simp only [slope_def_field, D_Z_zero hb0, sub_zero]
  have hlog_tendsto : Tendsto (fun ρ : ℝ => Real.log (1 + Real.exp (D_Z b ρ / ρ))) (𝓝[>] 0)
      (𝓝 (Real.log (1 + (1 - b) * K0_Z b))) := by
    have hposK : 0 < (1 - b) * K0_Z b := mul_pos (by linarith) (Real.rpow_pos_of_pos hb0 _)
    have h1 : Tendsto (fun ρ => Real.exp (D_Z b ρ / ρ)) (𝓝[>] 0) (𝓝 ((1 - b) * K0_Z b)) := by
      have h := (Real.continuous_exp.tendsto _).comp hD_slope
      rwa [Real.exp_log hposK] at h
    have h2 : Tendsto (fun ρ => 1 + Real.exp (D_Z b ρ / ρ)) (𝓝[>] 0)
        (𝓝 (1 + (1 - b) * K0_Z b)) := tendsto_const_nhds.add h1
    exact (Real.continuousAt_log (by linarith)).tendsto.comp h2
  have hnhds : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hnhds]
  refine hlog_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρpos : 0 < ρ := hρ
  rw [slope_def_field, A_func_zero hb0 hb1, sub_zero, sub_zero,
    A_func_eq_A_closed hb0 hb1 hρpos, A_closed_eq_D_Z hb0 hb1 hρpos,
    mul_div_cancel_left₀ _ hρpos.ne']

lemma w_Z_one {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : w_Z b 1 = 1 / 2 := by
  unfold w_Z K_Z
  have hs : b ^ (1 / (1 + (1 : ℝ))) = zParam b := by
    unfold zParam; rw [Real.sqrt_eq_rpow]; norm_num
  rw [hs, div_one, Real.rpow_one]
  have hz0 := zParam_pos hb0
  have hz1 := zParam_lt_one hb1
  have h1b : 1 - b = (1 - zParam b) * (1 + zParam b) := by
    have := zParam_sq hb0.le; nlinarith
  rw [h1b]
  have h1 : (1 - zParam b) / ((1 - zParam b) * (1 + zParam b)) = 1 / (1 + zParam b) := by
    field_simp [show 1 - zParam b ≠ 0 by linarith, show 1 + zParam b ≠ 0 by linarith]
  rw [h1]
  field_simp [show 1 + zParam b ≠ 0 by linarith]; ring

lemma A_func_one {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : A_func b 1 = aParam b := by
  rw [A_func_eq_A_closed hb0 hb1 one_pos, aParam_eq_log_two_div hb0]
  unfold A_closed K_Z
  have hs : b ^ (1 / (1 + (1 : ℝ))) = zParam b := by
    unfold zParam; rw [Real.sqrt_eq_rpow]; norm_num
  rw [hs, div_one, Real.rpow_one, one_mul]
  have hz0 := zParam_pos hb0
  have hz1 := zParam_lt_one hb1
  have h1b : 1 - b = (1 - zParam b) * (1 + zParam b) := by
    have := zParam_sq hb0.le; nlinarith
  rw [h1b]
  congr 1
  field_simp [show 1 - zParam b ≠ 0 by linarith, show 1 + zParam b ≠ 0 by linarith]
  ring

lemma A_func_hasDerivAt_one {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (A_func b) (tZ b) 1 := by
  have hcongr : A_func b =ᶠ[𝓝 1] fun r => r * Real.log (1 + Real.exp (D_Z b r / r)) := by
    filter_upwards [Ioi_mem_nhds one_pos] with r hr
    rw [A_func_eq_A_closed hb0 hb1 hr, A_closed_eq_D_Z hb0 hb1 hr]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  set u := TParam b / (1 + (1 : ℝ))
  set D' := Real.log (1 - Real.exp (-u)) - u * Real.exp (-u) / (1 - Real.exp (-u))
  have hD := D_Z_hasDerivAt hb0 hb1 (by norm_num : (-1 : ℝ) < 1)
  have hq : HasDerivAt (fun x => D_Z b x / x) ((D' * 1 - D_Z b 1) / 1 ^ 2) 1 := by
    convert hD.fun_div (hasDerivAt_id' 1) one_ne_zero using 1; ring
  have he : HasDerivAt (fun x => 1 + Real.exp (D_Z b x / x))
      (Real.exp (D_Z b 1 / 1) * ((D' * 1 - D_Z b 1) / 1 ^ 2)) 1 := by
    have := (hasDerivAt_const 1 (1 : ℝ)).fun_add hq.exp
    convert this using 1; ring
  have h1e_pos : 0 < 1 + Real.exp (D_Z b 1 / 1) := by positivity
  have hl := he.log h1e_pos.ne'
  have hprod := (hasDerivAt_id' 1).fun_mul hl
  convert hprod using 1
  have hz0 := zParam_pos hb0
  have hz1 := zParam_lt_one hb1
  have heu : Real.exp (-u) = zParam b := by
    dsimp only [u]
    rw [TParam_eq_neg_log hb0, neg_div, neg_neg, show (1 : ℝ) + 1 = 2 by norm_num,
      div_eq_mul_inv, ← one_div, ← Real.rpow_def_of_pos hb0, ← Real.sqrt_eq_rpow]
    rfl
  have hu_eq : u = -Real.log (zParam b) := by
    dsimp only [u, TParam, dParam]; ring
  have h1z : 0 < 1 - zParam b := by linarith
  have h1pz : 0 < 1 + zParam b := by linarith
  have h1b : 1 - b = (1 - zParam b) * (1 + zParam b) := by
    have := zParam_sq hb0.le; nlinarith
  have hD1 : D_Z b 1 = Real.log ((1 - zParam b) / (1 + zParam b)) := by
    unfold D_Z
    have : -TParam b / (1 + (1 : ℝ)) = -u := by dsimp only [u]; ring
    rw [this, heu, h1b, Real.log_mul h1z.ne' h1pz.ne', Real.log_div h1z.ne' h1pz.ne']
    ring
  have hexpD1 : Real.exp (D_Z b 1 / 1) = (1 - zParam b) / (1 + zParam b) := by
    rw [div_one, hD1, Real.exp_log (div_pos h1z h1pz)]
  have h1pexp : 1 + Real.exp (D_Z b 1) = 2 / (1 + zParam b) := by
    have hexpD1' : Real.exp (D_Z b 1) = (1 - zParam b) / (1 + zParam b) := by
      rw [hD1, Real.exp_log (div_pos h1z h1pz)]
    rw [hexpD1']; field_simp [h1pz.ne']; ring
  have hθ : Real.exp (D_Z b 1) / (1 + Real.exp (D_Z b 1)) = (1 - zParam b) / 2 := by
    have hexpD1' : Real.exp (D_Z b 1) = (1 - zParam b) / (1 + zParam b) := by
      rw [hD1, Real.exp_log (div_pos h1z h1pz)]
    rw [h1pexp, hexpD1']; field_simp [h1pz.ne']
  have hD'sub : D' - D_Z b 1 = Real.log (1 + zParam b) + zParam b * Real.log (zParam b) / (1 - zParam b) := by
    dsimp only [D']
    rw [heu, hu_eq, hD1, Real.log_div h1z.ne' h1pz.ne']
    ring
  have hq_eq : 1 - qParam b = 1 / (1 + zParam b) := by
    unfold qParam; field_simp [h1pz.ne']; ring
  unfold tZ
  rw [h_eq, hq_eq]
  unfold qParam
  rw [Real.log_div hz0.ne' h1pz.ne', Real.log_div one_ne_zero h1pz.ne', Real.log_one]
  simp only [one_mul, div_one, one_pow, mul_one]
  have hlog2 : Real.log (1 + Real.exp (D_Z b 1)) = Real.log 2 - Real.log (1 + zParam b) := by
    rw [h1pexp, Real.log_div two_ne_zero h1pz.ne']
  have hterm2 : Real.exp (D_Z b 1) * (D' - D_Z b 1) / (1 + Real.exp (D_Z b 1)) =
      (1 - zParam b) / 2 * (Real.log (1 + zParam b) + zParam b * Real.log (zParam b) / (1 - zParam b)) := by
    rw [mul_div_right_comm, hθ, hD'sub]
  rw [hlog2, hterm2]
  field_simp [h1z.ne', h1pz.ne']
  ring

lemma tZ_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < tZ b := by
  unfold tZ
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hq : h (qParam b) ≤ Real.log 2 := h_le_log_two _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

lemma A_func_continuousOn_Ici {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousOn (A_func b) (Set.Ici 0) := by
  intro ρ hρ
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hρ) with rfl | hρpos
  · exact (A_func_hasDerivWithinAt_zero hb0 hb1).continuousWithinAt
  · have hcongr : A_func b =ᶠ[𝓝 ρ] fun x => x * Real.log (1 + Real.exp (D_Z b x / x)) := by
      filter_upwards [Ioi_mem_nhds hρpos] with x hx
      rw [A_func_eq_A_closed hb0 hb1 hx, A_closed_eq_D_Z hb0 hb1 hx]
    have hD_cont : ContinuousAt (D_Z b) ρ := (D_Z_hasDerivAt hb0 hb1 (by linarith)).continuousAt
    have hexp_cont : ContinuousAt (fun x => Real.exp (D_Z b x / x)) ρ :=
      Real.continuous_exp.continuousAt.comp (hD_cont.div continuousAt_id hρpos.ne')
    have h1e : 1 + Real.exp (D_Z b ρ / ρ) ≠ 0 := by positivity
    have hlog_cont : ContinuousAt (fun x => Real.log (1 + Real.exp (D_Z b x / x))) ρ :=
      ContinuousAt.log (continuousAt_const.add hexp_cont) h1e
    have hcont_at : ContinuousAt (fun x => x * Real.log (1 + Real.exp (D_Z b x / x))) ρ :=
      continuousAt_id.mul hlog_cont
    exact (hcont_at.congr hcongr.symm).continuousWithinAt

lemma A_func_concaveOn_Ici {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ConcaveOn ℝ (Set.Ici 0) (A_func b) := by
  have hconc_Ioi := A_func_strictConcaveOn hb0 hb1
  have hcont := A_func_continuousOn_Ici hb0 hb1
  refine ⟨convex_Ici 0, ?_⟩
  intro u hu v hv s t hs ht hst
  have hshift : ∀ w : ℝ, Tendsto (fun ε : ℝ => w + ε) (𝓝[>] (0 : ℝ)) (𝓝[≥] w) := by
    intro w
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := w)).add
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hε])
  have hlim : Tendsto (fun ε : ℝ => s * A_func b (u + ε) + t * A_func b (v + ε)) (𝓝[>] 0)
      (𝓝 (s * A_func b u + t * A_func b v)) := by
    have hAu := ((hcont u hu).mono (Set.Ici_subset_Ici.mpr hu)).tendsto.comp (hshift u)
    have hAv := ((hcont v hv).mono (Set.Ici_subset_Ici.mpr hv)).tendsto.comp (hshift v)
    exact (hAu.const_mul s).add (hAv.const_mul t)
  have hlim_rhs : Tendsto (fun ε : ℝ => A_func b (s * u + t * v + ε)) (𝓝[>] 0)
      (𝓝 (A_func b (s * u + t * v))) := by
    have hsuv : s * u + t * v ∈ Set.Ici (0 : ℝ) := by
      simpa only [smul_eq_mul] using convex_Ici 0 hu hv hs ht hst
    exact ((hcont _ hsuv).mono (Set.Ici_subset_Ici.mpr hsuv)).tendsto.comp (hshift (s * u + t * v))
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto hlim hlim_rhs
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have huε : u + ε ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hu])
  have hvε : v + ε ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hv])
  have h1 := hconc_Ioi.concaveOn.2 huε hvε hs ht hst
  simp only [smul_eq_mul] at h1
  have hcomb : s * (u + ε) + t * (v + ε) = s * u + t * v + ε := by nlinarith
  rwa [hcomb] at h1

lemma tZ_lt_aParam_and_aParam_lt_CZ {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    tZ b < aParam b ∧ aParam b < C_Z b := by
  have hconc_Ioi := A_func_strictConcaveOn hb0 hb1
  have hconc_Ici := A_func_concaveOn_Ici hb0 hb1
  have hconc_Ici_2 := hconc_Ici.2
  have hconc_Ioi_2 := hconc_Ioi.2
  have hmid : (1 / 2 : ℝ) * aParam b < A_func b (1 / 2) := by
    have hq := @hconc_Ici_2 0 (Set.mem_Ici.mpr (le_refl 0)) 1 (Set.mem_Ici.mpr zero_le_one)
      (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, A_func_zero hb0 hb1, A_func_one hb0 hb1, mul_zero, zero_add, mul_one] at hq
    have hs := @hconc_Ioi_2 (1 / 4) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 4))
      1 (Set.mem_Ioi.mpr one_pos) (by norm_num)
      (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, A_func_one hb0 hb1] at hs
    have hpt : (2 / 3 : ℝ) * (1 / 4) + (1 / 3) * 1 = 1 / 2 := by norm_num
    rw [hpt] at hs
    linarith
  have hsec1 : tZ b ≤ 2 * (aParam b - A_func b (1 / 2)) := by
    have hlim : Tendsto (fun r => (A_func b r - A_func b 1) / (r - 1)) (𝓝[<] 1) (𝓝 (tZ b)) := by
      have hd := A_func_hasDerivAt_one hb0 hb1
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have h1 := hd.mono_left (nhdsWithin_mono 1 (fun r hr => ne_of_lt (Set.mem_Iio.mp hr)))
      refine h1.congr fun r => ?_
      simp [slope_def_field]
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hc := @hconc_Ici_2 (1 / 2) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      1 (Set.mem_Ici.mpr zero_le_one) (2 * (1 - r)) (2 * r - 1)
      (by linarith [hr.2]) (by linarith [hr.1]) (by ring)
    simp only [smul_eq_mul, A_func_one hb0 hb1] at hc
    have hpt : (2 * (1 - r)) * (1 / 2) + (2 * r - 1) * 1 = r := by ring
    rw [hpt] at hc
    rw [A_func_one hb0 hb1, div_le_iff_of_neg (by linarith [hr.2])]
    linarith
  have hsec0 : 2 * A_func b (1 / 2) ≤ C_Z b := by
    have hlim : Tendsto (fun r => (A_func b r - A_func b 0) / (r - 0)) (𝓝[>] 0) (𝓝 (C_Z b)) := by
      have hd := A_func_hasDerivWithinAt_zero hb0 hb1
      have hnhds : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
        ext x; simp [lt_iff_le_and_ne, ne_comm]
      rw [hasDerivWithinAt_iff_tendsto_slope, hnhds] at hd
      refine hd.congr fun r => ?_
      simp [slope_def_field]
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hc := @hconc_Ici_2 0 (Set.mem_Ici.mpr (le_refl 0))
      (1 / 2) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) (1 - 2 * r) (2 * r)
      (by linarith [hr.2]) (by linarith [hr.1]) (by ring)
    simp only [smul_eq_mul, A_func_zero hb0 hb1, mul_zero, zero_add] at hc
    have hpt : (2 * r) * (1 / 2) = r := by ring
    rw [hpt] at hc
    rw [A_func_zero hb0 hb1, sub_zero, sub_zero, le_div_iff₀ hr.1]
    linarith
  constructor <;> linarith

lemma tZ_lt_CZ {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : tZ b < C_Z b :=
  lt_trans (tZ_lt_aParam_and_aParam_lt_CZ hb0 hb1).1 (tZ_lt_aParam_and_aParam_lt_CZ hb0 hb1).2

end InfoTheory.PaperProofs.CompoundBscZReliability
