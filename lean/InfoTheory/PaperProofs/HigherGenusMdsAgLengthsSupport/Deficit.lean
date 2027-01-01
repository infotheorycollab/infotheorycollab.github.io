module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Growth
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open scoped Pointwise Classical ComplexConjugate

variable {ι G : Type*} [Fintype ι] [Group G] (e : ι → G →* Circle)

/-- Evaluation at a finite indexed family of points. For the dual of a Jacobian,
take e i χ = χ([i-P₀]). -/
def charSum (x : G) : ℂ := ∑ i, (e i x : ℂ)

noncomputable def deficit (x : G) : ℝ := Fintype.card ι - ‖charSum e x‖

def spectrum (L : ℝ) : Set G := {x | deficit e x ≤ L}

theorem deficit_one : deficit e 1 = 0 := by
  simp [deficit, charSum]

theorem deficit_inv (x : G) : deficit e x⁻¹ = deficit e x := by
  have h : charSum e x⁻¹ = conj (charSum e x) := by
    simp only [charSum, map_inv, Circle.coe_inv_eq_conj, map_sum]
  simp [deficit, h]

noncomputable def energy (x : G) (z : ℂ) : ℝ := ∑ i, ‖(e i x : ℂ) - z‖ ^ 2

lemma energy_eq (x : G) {z : ℂ} (hz : ‖z‖ = 1) :
    energy e x z = 2 * ((Fintype.card ι : ℝ) - (charSum e x * conj z).re) := by
  simp only [energy, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Circle.normSq_coe, Complex.normSq_eq_norm_sq z, hz, one_pow,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, charSum]
  ring

lemma phase (s : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (s * conj z).re = ‖s‖ := by
  by_cases hs : s = 0
  · exact ⟨1, by simp, by simp [hs]⟩
  have h := norm_ne_zero_iff.mpr hs
  refine ⟨s / ↑‖s‖, by rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self h], ?_⟩
  rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr h), Complex.ofReal_re]

lemma energy_min (x : G) {z : ℂ} (hz : ‖z‖ = 1) :
    2 * deficit e x ≤ energy e x z := by
  rw [energy_eq e x hz]
  have h := Complex.re_le_norm (charSum e x * conj z)
  rw [norm_mul, Complex.norm_conj, hz, mul_one] at h
  unfold deficit
  linarith

lemma product_distance (a b z w : ℂ) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) :
    ‖a*b - z*w‖ ≤ ‖a-z‖ + ‖b-w‖ := by
  rw [show a*b-z*w = (a-z)*b + z*(b-w) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, hb, hz, one_mul, mul_one])

lemma deficit_mul (x y : G) {m L : ℝ} (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hx : deficit e x ≤ m^2 * L) (hy : deficit e y ≤ L) :
    deficit e (x*y) ≤ (m+1)^2 * L := by
  obtain ⟨z,hz,hzx⟩ := phase (charSum e x)
  obtain ⟨w,hw,hwy⟩ := phase (charSum e y)
  let f (i : ι) := ‖(e i x : ℂ) - z‖
  let g (i : ι) := ‖(e i y : ℂ) - w‖
  have hfx : ∑ i, f i ^ 2 ≤ 2 * (m^2 * L) := by
    change energy e x z ≤ _
    rw [energy_eq e x hz, hzx]
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have hgy : ∑ i, g i ^ 2 ≤ 2 * L := by
    change energy e y w ≤ _
    rw [energy_eq e y hw, hwy]
    exact mul_le_mul_of_nonneg_left hy (by norm_num)
  have cross : ∑ i, f i * g i ≤ 2*m*L := by
    have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
      (mul_le_mul hfx hgy (by positivity) (by positivity))
    exact le_of_sq_le_sq (h.trans_eq (by ring)) (by positivity)
  have h := energy_min e (x*y) (z := z*w) (by rw [norm_mul, hz, hw, one_mul])
  have h' : energy e (x*y) (z*w) ≤ ∑ i, (f i ^ 2 + g i ^ 2 + 2 * (f i * g i)) := by
    apply Finset.sum_le_sum
    intro i _
    rw [map_mul, Circle.coe_mul, show f i ^ 2 + g i ^ 2 + 2 * (f i * g i) =
      (f i + g i)^2 by ring]
    exact pow_le_pow_left₀ (norm_nonneg _) (product_distance _ _ _ _ (Circle.norm_coe _) hz) _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  linarith

theorem deficit_pow {L : ℝ} (hL : 0 ≤ L) (m : ℕ) {x : G} (hx : x ∈ spectrum e L ^ m) :
    deficit e x ≤ (m : ℝ)^2 * L := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    simp [hx, deficit_one]
  | succ m ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
    rw [Nat.cast_succ]
    exact deficit_mul e a b (Nat.cast_nonneg _) hL (ih ha) hb

/-- Lemma 5, including the ceiling and its real-valued relaxation. -/
theorem deficit_growth [Fintype G] {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    let B := spectrum e L
    (1 : G) ∈ B ∧ B = B⁻¹ ∧
    (∀ x ∈ B^m, deficit e x ≤ (m : ℝ)^2 * L) ∧
    (B^m ≠ (Subgroup.closure B : Set G) →
      ((m+2)/3) * Fintype.card B ≤ Fintype.card ↥(B^m) ∧
      (m : ℝ)/3 * Fintype.card B ≤ ↑((m+2)/3 * Fintype.card B : ℕ)) := by
  intro B
  have h1 : (1 : G) ∈ B := by show deficit e 1 ≤ L; rwa [deficit_one]
  have hi (x : G) : x⁻¹ ∈ B ↔ x ∈ B := by
    change deficit e x⁻¹ ≤ L ↔ deficit e x ≤ L
    rw [deficit_inv]
  refine ⟨h1, Set.ext fun x => (hi x).symm, fun x hx => deficit_pow e hL m hx, fun h =>
    ⟨?_, ?_⟩⟩
  · convert! packed h1 (fun x => (hi x).mpr) h using 1
    congr 1
    exact Subsingleton.elim _ _
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  exact_mod_cast (show m ≤ ((m+2)/3)*3 by omega)
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
