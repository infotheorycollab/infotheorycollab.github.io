module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Deficit
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset
open scoped Classical ComplexConjugate

variable {ι G β : Type*} [Fintype ι] [Group G] [Fintype β]
variable {e : ι → G →* Circle} {R r : ℝ} {g : ℕ}

/-- The precise Hasse–Weil and Artin–Weil inputs used below. Degree m+1
is indexed by m, and r = √q. The same angles must work at all degrees,
for every choice of base point in the evaluation set. -/
structure TraceData (e : ι → G →* Circle) (r : ℝ) (g : ℕ) where
  size : ℕ → ℕ
  points : ι ↪ Fin (size 0)
  eval : ι → (m : ℕ) → Fin (size m) → G →* Circle
  base : ∀ p i x, (eval p 0 (points i) x : ℂ) = e i x * conj (e p x : ℂ)
  angle : ι → G → Fin (2*g-2) → ℝ
  weil : ∀ m, (size m : ℝ) ≤ (r^(m+1))^2 + 1 + 2*g*r^(m+1)
  artin : ∀ p x, x ≠ 1 → ∀ m, (charSum (eval p m) x).re =
    -(r^(m+1)) * ∑ j, Real.cos (((m:ℝ)+1) * angle p x j)

def centred (e : ι → G →* Circle) (t : β → G) (p i : ι) : ℂ :=
  ∑ b, (e i (t b) : ℂ) * conj (e p (t b) : ℂ)

lemma centre_total (e : ι → G →* Circle) (t : β → G) :
    ∑ p, ∑ i, (centred e t p i).re = ∑ b, ‖charSum e (t b)‖^2 := by
  simp only [centred, Complex.re_sum]
  simp_rw [show ∀ p, ∑ i, ∑ b, ((e i (t b) : ℂ) * conj (e p (t b) : ℂ)).re =
    ∑ b, ∑ i, ((e i (t b) : ℂ) * conj (e p (t b) : ℂ)).re from fun p => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp_rw [← Complex.re_sum, ← sum_mul, ← mul_sum, ← map_sum]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rfl

lemma centre_choice [Nonempty ι] (t : β → G) (h : ∀ b, deficit e (t b) ≤ R) :
    ∃ p, ((Fintype.card ι:ℝ) - 4 * R) * (Fintype.card β:ℝ)^2 ≤
      ∑ i, ‖centred e t p i‖^2 := by
  let n : ℝ := Fintype.card ι
  let s : ℝ := Fintype.card β
  have hs : 0 ≤ s := by unfold s; positivity
  have hn : 0 ≤ n := by unfold n; positivity
  have lower (b : β) : n * (n - 2*R) ≤ ‖charSum e (t b)‖^2 := by
    have h' : n - ‖charSum e (t b)‖ ≤ R := h b
    nlinarith [sq_nonneg (n - ‖charSum e (t b)‖)]
  have avg : ∑ _ : ι, (n-2*R)*s ≤ ∑ p, ∑ i, (centred e t p i).re := by
    rw [centre_total]
    refine le_trans ?_ (sum_le_sum (fun b _ => lower b))
    simp only [sum_const, card_univ, nsmul_eq_mul, s, n]
    exact le_of_eq (by ring)
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty avg
  have hlin (i : ι) : 2*s*(centred e t p i).re - s^2 ≤ ‖centred e t p i‖^2 := by
    nlinarith [sq_nonneg ((centred e t p i).re-s), sq_nonneg (centred e t p i).im,
      Complex.sq_norm_sub_sq_re (centred e t p i)]
  refine ⟨p, le_trans ?_ (sum_le_sum fun i _ => hlin i)⟩
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  change (n-4*R)*s^2 ≤ 2*s* _ - n*s^2
  nlinarith [mul_le_mul_of_nonneg_left hp hs]

def pairSum (e : ι → G →* Circle) (t : β → G) : ℝ :=
  ∑ b, ∑ d, (charSum e (t b * (t d)⁻¹)).re

lemma pairSum_eq (e : ι → G →* Circle) (t : β → G) :
    pairSum e t = ∑ i, ‖∑ b, (e i (t b) : ℂ)‖^2 := by
  simp only [pairSum, charSum, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
    Complex.re_sum]
  simp_rw [show ∀ b, ∑ d, ∑ i, ((e i (t b) : ℂ) * conj (e i (t d) : ℂ)).re =
    ∑ i, ∑ d, ((e i (t b) : ℂ) * conj (e i (t d) : ℂ)).re from fun b => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma pairSum_base [Nonempty ι] (D : TraceData e r g) (t : β → G)
    (h : ∀ b, deficit e (t b) ≤ R) :
    ∃ p, ((Fintype.card ι:ℝ)-4*R)*(Fintype.card β:ℝ)^2 ≤ pairSum (D.eval p 0) t := by
  obtain ⟨p,hp⟩ := centre_choice t h
  refine ⟨p, hp.trans ?_⟩
  rw [pairSum_eq]
  let f (i : Fin (D.size 0)) := ‖∑ b, (D.eval p 0 i (t b) : ℂ)‖^2
  have hm : ∑ i ∈ univ.map D.points, f i ≤ ∑ i, f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  rw [sum_map] at hm
  simpa only [f, D.base, centred] using hm

def correction (r : ℝ) (g : ℕ) (c : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ range M, c (m+1) * (r^(m+2) + 1/r^m + 2*g*r)

def weighted (D : TraceData e r g) (p : ι) (c : ℕ → ℝ) (M : ℕ) (x : G) : ℝ :=
  ∑ m ∈ range M, (c (m+1) / r^m) * (charSum (D.eval p m) x).re

def CosinePositive (c : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ m ∈ range M, c (m+1) * Real.cos (((m:ℝ)+1)*θ)

variable {c : ℕ → ℝ} {M : ℕ}

omit [Fintype ι] in
lemma weighted_one (D : TraceData e r g) (hr : 0 < r) (p : ι)
    (hc : ∀ m < M, 0 ≤ c (m+1)) : weighted D p c M 1 ≤ correction r g c M := by
  apply sum_le_sum
  intro m hm
  have h : (charSum (D.eval p m) 1).re = D.size m := by simp [charSum]
  rw [h]
  refine (mul_le_mul_of_nonneg_left (D.weil m)
    (div_nonneg (hc m (mem_range.mp hm)) (by positivity))).trans_eq ?_
  rw [show m+2=m+1+1 by omega, pow_succ, pow_succ]
  field_simp
  ring

omit [Fintype ι] in
lemma weighted_other (D : TraceData e r g) (hr : 0 < r) (hg : 1 ≤ g) (p : ι)
    (hc : CosinePositive c M) (x : G) (hx : x ≠ 1) : weighted D p c M x ≤ (g-1:ℝ)*r := by
  let f (j : Fin (2*g-2)) (m : ℕ) := c (m+1) * Real.cos (((m:ℝ)+1)*D.angle p x j)
  have he : weighted D p c M x = ∑ j, -r * ∑ m ∈ range M, f j m := by
    unfold weighted
    simp_rw [mul_sum, D.artin p x hx, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro m _
    unfold f
    rw [pow_succ]
    field_simp
  rw [he]
  have hu (j : Fin (2*g-2)) : -r * ∑ m ∈ range M, f j m ≤ r/2 := by
    have h : 0 ≤ 1 + 2 * ∑ m ∈ range M, f j m := hc _
    nlinarith
  refine (sum_le_sum fun j _ => hu j).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fintype ι] in
lemma weighted_pairs (D : TraceData e r g) (p : ι) (t : β → G)
    (c : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ range M, (c (m+1) / r^m) * pairSum (D.eval p m) t =
      ∑ b, ∑ d, weighted D p c M (t b * (t d)⁻¹) := by
  simp only [pairSum, mul_sum, weighted]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

omit [Fintype ι] in
lemma weighted_bound (D : TraceData e r g) (hr : 0 < r) (hg : 1 ≤ g) (p : ι)
    (t : β ↪ G) (hc : ∀ m < M, 0 ≤ c (m+1)) (hp : CosinePositive c M) :
    ∑ m ∈ range M, (c (m+1) / r^m) * pairSum (D.eval p m) t ≤
      (Fintype.card β:ℝ) * (correction r g c M + ((Fintype.card β:ℝ) - 1)*((g:ℝ)-1)*r) := by
  rw [weighted_pairs]
  let u := ((g:ℝ)-1)*r
  have bound (b d : β) : weighted D p c M (t b * (t d)⁻¹) ≤
      (if b = d then correction r g c M - u else 0) + u := by
    split_ifs with h
    · rw [h, mul_inv_cancel, sub_add_cancel]
      exact weighted_one D hr p hc
    · rw [zero_add]
      exact weighted_other D hr hg p hp _ (mt mul_inv_eq_one.mp (fun he => h (t.injective he)))
  refine (sum_le_sum fun b _ => sum_le_sum fun d _ => bound b d).trans_eq ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, u]
  ring

/-- Proposition 1. β indexes T without repetitions. No lower bound on n-2R
is needed, since the tangent-line inequality for |z|² works for any real part.
The exact inputs from the classical theory are listed in TraceData. -/
theorem master_formula [Nonempty ι] [Nonempty β]
    (D : TraceData e r g) (hr : 0 < r) (hg : 1 ≤ g) (t : β ↪ G)
    (h : ∀ b, deficit e (t b) ≤ R) (hM : 1 ≤ M) (hc : ∀ m < M, 0 ≤ c (m+1))
    (hc1 : 0 < c 1) (hp : CosinePositive c M) :
    (Fintype.card ι:ℝ) - 4*R ≤ (g-1:ℝ) / c 1 * (1 - 1/(Fintype.card β:ℝ)) * r +
      correction r g c M / (c 1 * Fintype.card β) := by
  obtain ⟨p,hp'⟩ := pairSum_base D t h
  let s : ℝ := Fintype.card β
  have hs : 0 < s := by unfold s; positivity
  let f (m : ℕ) := (c (m+1) / r^m) * pairSum (D.eval p m) t
  have hlow : f 0 ≤ ∑ m ∈ range M, f m := by
    apply single_le_sum (f := f) _ (mem_range.mpr (show 0 < M from hM))
    intro m hm
    dsimp [f]
    rw [pairSum_eq]
    exact mul_nonneg (div_nonneg (hc m (mem_range.mp hm)) (by positivity)) (by positivity)
  have hh := hlow.trans (weighted_bound D hr hg p t hc hp)
  simp only [f, zero_add, pow_zero, div_one] at hh
  have he := (mul_le_mul_of_nonneg_left hp' hc1.le).trans hh
  apply le_of_mul_le_mul_left _ (show 0 < c 1 * s^2 by positivity)
  refine le_trans (le_of_eq (by rw [mul_assoc, mul_comm (s^2)])) (he.trans_eq ?_)
  change s * (correction r g c M + (s - 1)*((g:ℝ)-1)*r) =
    c 1 * s^2 * ((g-1:ℝ) / c 1 * (1 - 1/s) * r + correction r g c M / (c 1 * s))
  field_simp
  ring

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
