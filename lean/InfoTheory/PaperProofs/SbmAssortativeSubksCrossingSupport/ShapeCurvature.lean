import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Shape
/-! Curvature of the Potts contribution to z φ''(z). For negative λ,
pair each odd term with the immediately following even term. -/
open Set
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

def pottsDen (q t z : ℝ) := 1-t+q*t*z
def pottsG (q t z : ℝ) := q*t^2*z / pottsDen q t z

variable {q t x y z a b p : ℝ}

private theorem slope_diff (hxy : x < y) (hyz : y < z)
    (hx : 0 < pottsDen q t x) (hy : 0 < pottsDen q t y) (hz : 0 < pottsDen q t z) :
    (pottsG q t y - pottsG q t x)/(y-x) - (pottsG q t z - pottsG q t y)/(z-y) =
    q^2 * (z-x) * (t^3*(1-t)/(pottsDen q t x * pottsDen q t y * pottsDen q t z)) := by
  have h₁ := sub_pos.mpr hxy
  have h₂ := sub_pos.mpr hyz
  unfold pottsG
  field_simp
  unfold pottsDen
  ring

theorem concave_pottsG (hq : 0 < q) (ht : 0 ≤ t) (ht' : t < 1) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (pottsG q t) := by
  apply concaveOn_of_slope_anti_adjacent (convex_Icc _ _)
  intro x y z hx hz hxy hyz
  have D (u : ℝ) (hu : 0 ≤ u) : 0 < pottsDen q t u :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht') (by positivity)
  rw [← sub_nonneg, slope_diff hxy hyz (D x hx.1) (D y (hx.1.trans hxy.le)) (D z hz.1)]
  have := sub_pos.mpr (hxy.trans hyz)
  exact mul_nonneg (by positivity) (div_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr ht'.le))
    (mul_nonneg (mul_nonneg (D x hx.1).le (D y (hx.1.trans hxy.le)).le) (D z hz.1).le))

private theorem pair_coeff (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ a/2) (hp' : p ≤ 1)
    {A B : ℝ} (hA : 0 < A) (hA' : A ≤ (1+a)^3) (hB : (1-b)^3 ≤ B) :
    (-a)^3*(1-(-a))/A + p*(b^3*(1-b)/B) ≤ 0 := by
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < 1-b := by linarith
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) hB
  have main : b^3/(1-b)^2 ≤ a^3/(1+a)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (a/2)^3 * (2*(1-b))^2 :=
        mul_le_mul (pow_le_pow_left₀ hb hb' _) (pow_le_pow_left₀ h₁.le (by linarith) _)
          (sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ a^3 * (1-b)^2 by positivity]
  have left : a^3 / (1+a)^2 ≤ a^3*(1+a)/A := by
    calc
      _ = a^3*(1+a)/(1+a)^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hA hA'
  have right : p*(b^3*(1-b)/B) ≤ b^3/(1-b)^2 := by
    calc
      _ ≤ b^3*(1-b)/B := mul_le_of_le_one_left (by positivity) hp'
      _ ≤ b^3*(1-b)/(1-b)^3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hB
      _ = _ := by field_simp
  rw [show (-a)^3*(1-(-a))/A = -(a^3*(1+a)/A) by ring]
  linarith

/-- Pairwise cancellation dominates the even terms without using an infinite
series of third derivatives. Here a = |λ|^(2k+1), b = a|λ|. -/
theorem convex_pottsG_pair (hq : 0 < q) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (haq : q*a < 1+a) (hb : 0 ≤ b) (hb' : b ≤ a/2) (hp : p ≤ 1) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun u => pottsG q (-a) u + p * pottsG q b u) := by
  apply convexOn_of_slope_mono_adjacent (convex_Icc _ _)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hxy.le,hyz.le.trans hz.2⟩
  have A (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < pottsDen q (-a) u ∧ pottsDen q (-a) u ≤ 1+a := by
    unfold pottsDen
    constructor <;> nlinarith [mul_nonneg (mul_nonneg hq.le ha) hu.1,
      mul_le_of_le_one_right (mul_nonneg hq.le ha) hu.2]
  have B (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < pottsDen q b u ∧ 1-b ≤ pottsDen q b u := by
    unfold pottsDen
    constructor <;> linarith [mul_nonneg (mul_nonneg hq.le hb) hu.1]
  have ax := A x hx
  have ay := A y hy
  have az := A z hz
  have bx := B x hx
  have by' := B y hy
  have bz := B z hz
  have low : 0 < 1-b := by linarith
  have upper : 0 < 1+a := by linarith
  have co := pair_coeff ha ha' hb hb' hp (mul_pos (mul_pos ax.1 ay.1) az.1)
    (by rw [pow_succ,sq]; exact mul_le_mul (mul_le_mul ax.2 ay.2 ay.1.le upper.le) az.2 az.1.le (by positivity))
    (B := pottsDen q b x * pottsDen q b y * pottsDen q b z)
    (by rw [pow_succ,sq]; exact mul_le_mul (mul_le_mul bx.2 by'.2 low.le bx.1.le) bz.2 low.le (mul_nonneg bx.1.le by'.1.le))
  have hs := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg q) (sub_nonneg.mpr (hxy.trans hyz).le)) co
  have dn := slope_diff hxy hyz ax.1 ay.1 az.1
  have dp := slope_diff hxy hyz bx.1 by'.1 bz.1
  linear_combination hs + dn + p * dp

def pottsTrace (q p t : ℝ) (n : ℕ) (z : ℝ) :=
  ∑ k ∈ Finset.range n, p^k * pottsG q (t^(k+1)) z

theorem concave_pottsTrace (hq : 0 < q) (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 ≤ p) (n : ℕ) : ConcaveOn ℝ (Icc (0:ℝ) 1) (pottsTrace q p t n) := by
  induction n with
  | zero => unfold pottsTrace; simpa using (concaveOn_const (0:ℝ) (convex_Icc (0:ℝ) 1))
  | succ n ih =>
    have d := concave_pottsG hq (pow_nonneg ht (n+1)) (pow_lt_one₀ ht ht' (by omega))
    unfold pottsTrace at ih ⊢
    simpa only [pottsTrace,Finset.sum_range_succ,Pi.add_def,smul_eq_mul] using
      ih.add (d.smul (pow_nonneg hp n))

theorem convex_pottsTrace (hq : 3 ≤ q) (ha : 0 ≤ a) (haq : (q-1)*a < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (pottsTrace q p (-a) (2*n)) := by
  induction n with
  | zero => unfold pottsTrace; simpa using (convexOn_const (0:ℝ) (convex_Icc (0:ℝ) 1))
  | succ n ih =>
    have half : a ≤ 1/2 := by nlinarith
    let u := a^(2*n+1)
    have un : 0 ≤ u := pow_nonneg ha _
    have ua : u ≤ a := by
      unfold u
      rw [pow_succ]
      exact mul_le_of_le_one_left ha (pow_le_one₀ ha (by linarith))
    have uq : q*u < 1+u := by nlinarith
    have ub : u*a ≤ u/2 := by nlinarith
    have aux := convex_pottsG_pair (by linarith : 0 < q) un (ua.trans half)
      uq (mul_nonneg un ha) ub hp'
    have neg : (-a)^(2*n+1) = -u := by simp [u,pow_succ,pow_mul]
    have even : (-a)^(2*n+1+1) = u*a := by rw [pow_succ,neg,neg_mul_neg]
    have rep : pottsTrace q p (-a) (2*(n+1)) = pottsTrace q p (-a) (2*n) +
        (fun z => p^(2*n) • (pottsG q (-u) z + p * pottsG q (u*a) z)) := by
      funext z
      simp only [pottsTrace,mul_add,mul_one,Finset.sum_range_succ,neg,even,
        Pi.add_apply,smul_eq_mul]
      rw [pow_succ p (2*n)]
      ring
    rw [rep]
    exact ih.add (aux.smul (pow_nonneg hp _))

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for n in #[``concave_pottsTrace, ``convex_pottsTrace] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
