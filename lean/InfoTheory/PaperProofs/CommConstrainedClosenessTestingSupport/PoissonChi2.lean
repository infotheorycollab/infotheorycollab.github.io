import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.PoissonEnv

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-- Four-coordinate independent Poisson PMF `f_a(y) = ∏_{r=1}^4 e^{-a_r} a_r^{y_r} / y_r!`. -/
noncomputable def pois4 (a : Fin 4 → ℝ) (y : Fin 4 → ℕ) : ℝ :=
  ∏ r : Fin 4, poisPMF (a r) (y r)

/-- Heavy reference law `H = f_{(1,1,1,1)}`. -/
noncomputable def heavyPois4 (y : Fin 4 → ℕ) : ℝ :=
  pois4 (fun _ => 1) y

lemma pois4_nonneg {a : Fin 4 → ℝ} (ha : ∀ r, 0 ≤ a r) (y : Fin 4 → ℕ) :
    0 ≤ pois4 a y :=
  Finset.prod_nonneg fun r _ => poisPMF_nonneg (ha r) (y r)

lemma heavyPois4_pos (y : Fin 4 → ℕ) : 0 < heavyPois4 y := by
  unfold heavyPois4 pois4 poisPMF
  apply Finset.prod_pos
  intro r _
  positivity

/-- 1D Poisson inner-product identity at reference mean `1`. -/
lemma hasSum_pois1D_inner (a b : ℝ) :
    HasSum (fun m : ℕ => poisPMF a m * poisPMF b m / poisPMF 1 m)
      (Real.exp ((a - 1) * (b - 1))) := by
  have h := (hasSum_pow_div_factorial (a * b)).mul_left (Real.exp (1 - a - b))
  have hexp : Real.exp (1 - a - b) * Real.exp (a * b) = Real.exp ((a - 1) * (b - 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h
  refine h.congr_fun fun m => ?_
  unfold poisPMF
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have he1 : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
  have hexp' : Real.exp (-a) * Real.exp (-b) / Real.exp (-1) = Real.exp (1 - a - b) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  calc
    Real.exp (-a) * a ^ m / (m.factorial : ℝ) * (Real.exp (-b) * b ^ m / (m.factorial : ℝ)) /
        (Real.exp (-1) * 1 ^ m / (m.factorial : ℝ))
      = (Real.exp (-a) * Real.exp (-b) / Real.exp (-1)) * ((a * b) ^ m / (m.factorial : ℝ)) := by
        rw [one_pow, mul_one, mul_pow]
        field_simp [hfac, he1]
    _ = Real.exp (1 - a - b) * ((a * b) ^ m / (m.factorial : ℝ)) := by rw [hexp']

/-- Helper: product of two nonnegative summable series over a product type. -/
lemma hasSum_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    HasSum (fun p : α × β => f p.1 * g p.2) (s * t) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf0 hg0)

/-- 4D Poisson PMF sums to `1`. -/
lemma hasSum_pois4 {a : Fin 4 → ℝ} (ha : ∀ r, 0 ≤ a r) :
    HasSum (pois4 a) 1 := by
  let e : (Fin 4 → ℕ) ≃ (ℕ × ℕ) × (ℕ × ℕ) :=
    { toFun := fun y => ((y 0, y 1), (y 2, y 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun y => by
        funext r; fin_cases r <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩; rfl }
  rw [← e.symm.hasSum_iff]
  have h01 := hasSum_prod_mul (hasSum_poisPMF (a 0)) (hasSum_poisPMF (a 1))
    (poisPMF_nonneg (ha 0)) (poisPMF_nonneg (ha 1))
  have h23 := hasSum_prod_mul (hasSum_poisPMF (a 2)) (hasSum_poisPMF (a 3))
    (poisPMF_nonneg (ha 2)) (poisPMF_nonneg (ha 3))
  have h0123 := hasSum_prod_mul h01 h23
    (fun p => mul_nonneg (poisPMF_nonneg (ha 0) p.1) (poisPMF_nonneg (ha 1) p.2))
    (fun p => mul_nonneg (poisPMF_nonneg (ha 2) p.1) (poisPMF_nonneg (ha 3) p.2))
  simp only [mul_one] at h0123
  refine h0123.congr_fun fun p => ?_
  rcases p with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, pois4, Fin.prod_univ_four]
  have hv0 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 0 = y0 := rfl
  have hv1 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 1 = y1 := rfl
  have hv2 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 2 = y2 := rfl
  have hv3 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 3 = y3 := rfl
  rw [hv0, hv1, hv2, hv3]; ring

/-- 4D Poisson inner-product identity at reference mean `1`. -/
lemma hasSum_pois4_inner {a b : Fin 4 → ℝ} (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r) :
    HasSum (fun y : Fin 4 → ℕ => pois4 a y * pois4 b y / heavyPois4 y)
      (Real.exp (∑ r : Fin 4, (a r - 1) * (b r - 1))) := by
  let e : (Fin 4 → ℕ) ≃ (ℕ × ℕ) × (ℕ × ℕ) :=
    { toFun := fun y => ((y 0, y 1), (y 2, y 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun y => by
        funext r; fin_cases r <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩; rfl }
  rw [← e.symm.hasSum_iff]
  have hterm_nonneg : ∀ r : Fin 4, ∀ m : ℕ, 0 ≤ poisPMF (a r) m * poisPMF (b r) m / poisPMF 1 m := by
    intro r m
    have h1 := poisPMF_nonneg (ha r) m
    have h2 := poisPMF_nonneg (hb r) m
    have h3 : 0 < poisPMF 1 m := by unfold poisPMF; positivity
    positivity
  have h01 := hasSum_prod_mul (hasSum_pois1D_inner (a 0) (b 0)) (hasSum_pois1D_inner (a 1) (b 1))
    (hterm_nonneg 0) (hterm_nonneg 1)
  have h23 := hasSum_prod_mul (hasSum_pois1D_inner (a 2) (b 2)) (hasSum_pois1D_inner (a 3) (b 3))
    (hterm_nonneg 2) (hterm_nonneg 3)
  have h0123 := hasSum_prod_mul h01 h23
    (fun p => mul_nonneg (hterm_nonneg 0 p.1) (hterm_nonneg 1 p.2))
    (fun p => mul_nonneg (hterm_nonneg 2 p.1) (hterm_nonneg 3 p.2))
  have hexp :
      Real.exp ((a 0 - 1) * (b 0 - 1)) * Real.exp ((a 1 - 1) * (b 1 - 1)) *
      (Real.exp ((a 2 - 1) * (b 2 - 1)) * Real.exp ((a 3 - 1) * (b 3 - 1))) =
      Real.exp (∑ r : Fin 4, (a r - 1) * (b r - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_four]
    congr 1; ring
  rw [hexp] at h0123
  refine h0123.congr_fun fun p => ?_
  rcases p with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, pois4, heavyPois4, Fin.prod_univ_four]
  have hv0 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 0 = y0 := rfl
  have hv1 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 1 = y1 := rfl
  have hv2 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 2 = y2 := rfl
  have hv3 : (![y0, y1, y2, y3] : Fin 4 → ℕ) 3 = y3 := rfl
  rw [hv0, hv1, hv2, hv3]; ring

/-- Sign vectors `v = (1, -1, 1, -1)` and `w = (1, -1, -1, 1)`. -/
def vecV : Fin 4 → ℝ := ![1, -1, 1, -1]
def vecW : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Light block Poisson mixture `G_v` under `H_0`. -/
noncomputable def Gv (u α : ℝ) (y : Fin 4 → ℕ) : ℝ :=
  (1 / 2 : ℝ) * (pois4 (fun r => u * (1 + α * vecV r)) y +
                 pois4 (fun r => u * (1 - α * vecV r)) y)

/-- Light block Poisson mixture `G_w` under `H_1`. -/
noncomputable def Gw (u α : ℝ) (y : Fin 4 → ℕ) : ℝ :=
  (1 / 2 : ℝ) * (pois4 (fun r => u * (1 + α * vecW r)) y +
                 pois4 (fun r => u * (1 - α * vecW r)) y)

/-- **Lemma 3 (Four-Coordinate Poisson Mixture Chi-Square Identity).** -/
theorem hasSum_lemma_poisson_chi2 {u α : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasSum (fun y : Fin 4 → ℕ => (Gv u α y - Gw u α y) ^ 2 / heavyPois4 y)
      (2 * Real.exp (4 * (1 - u) ^ 2) * (Real.cosh (4 * u ^ 2 * α ^ 2) - 1)) := by
  let vp : Fin 4 → ℝ := fun r => u * (1 + α * vecV r)
  let vm : Fin 4 → ℝ := fun r => u * (1 - α * vecV r)
  let wp : Fin 4 → ℝ := fun r => u * (1 + α * vecW r)
  let wm : Fin 4 → ℝ := fun r => u * (1 - α * vecW r)
  have hvp : ∀ r, 0 ≤ vp r := fun r => by
    fin_cases r <;> simp [vp, vecV] <;> nlinarith
  have hvm : ∀ r, 0 ≤ vm r := fun r => by
    fin_cases r <;> simp [vm, vecV] <;> nlinarith
  have hwp : ∀ r, 0 ≤ wp r := fun r => by
    fin_cases r <;> simp [wp, vecW] <;> nlinarith
  have hwm : ∀ r, 0 ≤ wm r := fun r => by
    fin_cases r <;> simp [wm, vecW] <;> nlinarith
  have dot_vp_vp : (∑ r : Fin 4, (vp r - 1) * (vp r - 1)) = 4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2 := by
    simp [Fin.sum_univ_four, vp, vecV]; ring
  have dot_vm_vm : (∑ r : Fin 4, (vm r - 1) * (vm r - 1)) = 4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2 := by
    simp [Fin.sum_univ_four, vm, vecV]; ring
  have dot_vp_vm : (∑ r : Fin 4, (vp r - 1) * (vm r - 1)) = 4 * (1 - u) ^ 2 - 4 * u ^ 2 * α ^ 2 := by
    simp [Fin.sum_univ_four, vp, vm, vecV]; ring
  have dot_wp_wp : (∑ r : Fin 4, (wp r - 1) * (wp r - 1)) = 4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2 := by
    simp [Fin.sum_univ_four, wp, vecW]; ring
  have dot_wm_wm : (∑ r : Fin 4, (wm r - 1) * (wm r - 1)) = 4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2 := by
    simp [Fin.sum_univ_four, wm, vecW]; ring
  have dot_wp_wm : (∑ r : Fin 4, (wp r - 1) * (wm r - 1)) = 4 * (1 - u) ^ 2 - 4 * u ^ 2 * α ^ 2 := by
    simp [Fin.sum_univ_four, wp, wm, vecW]; ring
  have dot_vp_wp : (∑ r : Fin 4, (vp r - 1) * (wp r - 1)) = 4 * (1 - u) ^ 2 := by
    simp [Fin.sum_univ_four, vp, wp, vecV, vecW]; ring
  have dot_vp_wm : (∑ r : Fin 4, (vp r - 1) * (wm r - 1)) = 4 * (1 - u) ^ 2 := by
    simp [Fin.sum_univ_four, vp, wm, vecV, vecW]; ring
  have dot_vm_wp : (∑ r : Fin 4, (vm r - 1) * (wp r - 1)) = 4 * (1 - u) ^ 2 := by
    simp [Fin.sum_univ_four, vm, wp, vecV, vecW]; ring
  have dot_vm_wm : (∑ r : Fin 4, (vm r - 1) * (wm r - 1)) = 4 * (1 - u) ^ 2 := by
    simp [Fin.sum_univ_four, vm, wm, vecV, vecW]; ring
  have s_vp_vp := hasSum_pois4_inner hvp hvp; rw [dot_vp_vp] at s_vp_vp
  have s_vm_vm := hasSum_pois4_inner hvm hvm; rw [dot_vm_vm] at s_vm_vm
  have s_vp_vm := hasSum_pois4_inner hvp hvm; rw [dot_vp_vm] at s_vp_vm
  have s_wp_wp := hasSum_pois4_inner hwp hwp; rw [dot_wp_wp] at s_wp_wp
  have s_wm_wm := hasSum_pois4_inner hwm hwm; rw [dot_wm_wm] at s_wm_wm
  have s_wp_wm := hasSum_pois4_inner hwp hwm; rw [dot_wp_wm] at s_wp_wm
  have s_vp_wp := hasSum_pois4_inner hvp hwp; rw [dot_vp_wp] at s_vp_wp
  have s_vp_wm := hasSum_pois4_inner hvp hwm; rw [dot_vp_wm] at s_vp_wm
  have s_vm_wp := hasSum_pois4_inner hvm hwp; rw [dot_vm_wp] at s_vm_wp
  have s_vm_wm := hasSum_pois4_inner hvm hwm; rw [dot_vm_wm] at s_vm_wm
  -- Combine:
  -- `(Gv - Gw)^2 / H = (1/4) * (vp*vp + vm*vm + 2*vp*vm + wp*wp + wm*wm + 2*wp*wm
  --                             - 2*vp*wp - 2*vp*wm - 2*vm*wp - 2*vm*wm) / H`
  have hGv2 := ((s_vp_vp.add s_vm_vm).add (s_vp_vm.mul_left 2)).mul_left (1 / 4 : ℝ)
  have hGw2 := ((s_wp_wp.add s_wm_wm).add (s_wp_wm.mul_left 2)).mul_left (1 / 4 : ℝ)
  have hCross := (((s_vp_wp.add s_vp_wm).add (s_vm_wp.add s_vm_wm)).mul_left (1 / 2 : ℝ))
  have hAll := (hGv2.add hGw2).sub hCross
  have hval :
      (1 / 4 : ℝ) * (Real.exp (4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2) +
          Real.exp (4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2) +
          2 * Real.exp (4 * (1 - u) ^ 2 - 4 * u ^ 2 * α ^ 2)) +
      (1 / 4 : ℝ) * (Real.exp (4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2) +
          Real.exp (4 * (1 - u) ^ 2 + 4 * u ^ 2 * α ^ 2) +
          2 * Real.exp (4 * (1 - u) ^ 2 - 4 * u ^ 2 * α ^ 2)) -
      (1 / 2 : ℝ) * (Real.exp (4 * (1 - u) ^ 2) + Real.exp (4 * (1 - u) ^ 2) +
          (Real.exp (4 * (1 - u) ^ 2) + Real.exp (4 * (1 - u) ^ 2))) =
      2 * Real.exp (4 * (1 - u) ^ 2) * (Real.cosh (4 * u ^ 2 * α ^ 2) - 1) := by
    rw [Real.cosh_eq, Real.exp_add, Real.exp_sub]
    have hinv : Real.exp (4 * (1 - u) ^ 2) / Real.exp (4 * u ^ 2 * α ^ 2) =
        Real.exp (4 * (1 - u) ^ 2) * Real.exp (-(4 * u ^ 2 * α ^ 2)) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hinv]
    ring
  rw [hval] at hAll
  refine hAll.congr_fun fun y => ?_
  unfold Gv Gw
  change ((1 / 2 : ℝ) * (pois4 vp y + pois4 vm y) - (1 / 2 : ℝ) * (pois4 wp y + pois4 wm y)) ^ 2 / heavyPois4 y = _
  ring

theorem lemma_poisson_chi2 {u α : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑' y : Fin 4 → ℕ, (Gv u α y - Gw u α y) ^ 2 / heavyPois4 y) =
      2 * Real.exp (4 * (1 - u) ^ 2) * (Real.cosh (4 * u ^ 2 * α ^ 2) - 1) :=
  (hasSum_lemma_poisson_chi2 hu0 hu1 hα0 hα1).tsum_eq

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
