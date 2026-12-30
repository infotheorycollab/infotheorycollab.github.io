import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Fields
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Good

/-!
# The shift adapted to the hull

`Φ = ρ (b - Σ_n κ_n (b · τ_n) τ_n)`: the full imaginary part `b` outside the edge tubes, and only
the normal part of `b` in the core of a tube.
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- The three one-variable cutoffs. -/
structure Cut (L r₀ : ℝ) where
  ψ : S1
  θ : S1
  β : S1
  ψ01 : ∀ u, 0 ≤ ψ.f u ∧ ψ.f u ≤ 1
  ψ0 : ∀ u ≤ r₀, ψ.f u = 0
  ψ1 : ∀ u, r₀ + 1 ≤ u → ψ.f u = 1
  dψ0 : ∀ u < r₀, ψ.f' u = 0
  dψ1 : ∀ u, r₀ + 1 < u → ψ.f' u = 0
  θ01 : ∀ u, 0 ≤ θ.f u ∧ θ.f u ≤ 1
  θ1 : ∀ u, |u| ≤ 5 * L / 8 → θ.f u = 1
  θ0 : ∀ u, 3 * L / 4 ≤ |u| → θ.f u = 0
  dθ1 : ∀ u, |u| < 5 * L / 8 → θ.f' u = 0
  dθ0 : ∀ u, 3 * L / 4 < |u| → θ.f' u = 0
  β01 : ∀ u, 0 ≤ β.f u ∧ β.f u ≤ 1
  β1 : ∀ u, |u| ≤ 2 * (r₀ + 1 + L) → β.f u = 1
  β0 : ∀ u, 4 * (r₀ + 1 + L) ≤ |u| → β.f u = 0
  dβ0 : ∀ u, 4 * (r₀ + 1 + L) < |u| → β.f' u = 0

lemma exists_cut {L r₀ : ℝ} (hL : 0 < L) (hr : 0 < r₀) : Nonempty (Cut L r₀) := by
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := exists_step r₀
  obtain ⟨θ, b1, b2, b3, b4, b5⟩ := exists_plateau (a := 5 * L / 8) (b := 3 * L / 4)
    (by positivity) (by linarith)
  obtain ⟨β, c1, c2, c3, -, c5⟩ := exists_plateau (a := 2 * (r₀ + 1 + L))
    (b := 4 * (r₀ + 1 + L)) (by positivity) (by linarith)
  exact ⟨⟨ψ, θ, β, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, c1, c2, c3, c5⟩⟩

lemma tr_unit {n : ℝ × ℝ} (hn : IsUnitV n) : IsUnitV (tr n) := by
  unfold IsUnitV tr at *; simp only; linarith

namespace Cut
variable {L r₀ : ℝ} (c : Cut L r₀)

open Classical in
/-- Cutoff to the tube of `n`. -/
noncomputable def κ (n : ℝ × ℝ) : Fld :=
  if h : IsUnitV n then (Fld.ridge c.ψ n h).mul (Fld.ridge c.θ (tr n) (tr_unit h)) else Fld.const 0

/-- Radial cutoff. -/
noncomputable def ρ : Fld :=
  (Fld.const 1).add ((Fld.const (-1)).mul
    ((Fld.ridge c.β (1, 0) (by norm_num [IsUnitV])).mul
      (Fld.ridge c.β (0, 1) (by norm_num [IsUnitV]))))

lemma κ_eq {n : ℝ × ℝ} (h : IsUnitV n) : c.κ n =
    (Fld.ridge c.ψ n h).mul (Fld.ridge c.θ (tr n) (tr_unit h)) := by
  classical
  unfold κ; rw [dif_pos h]

lemma κ_f {n : ℝ × ℝ} (h : IsUnitV n) (y : ℝ × ℝ) :
    (c.κ n).f y = c.ψ.f (dot n y) * c.θ.f (dot (tr n) y) := by rw [κ_eq c h]; rfl
lemma κ_fx {n : ℝ × ℝ} (h : IsUnitV n) (y : ℝ × ℝ) : (c.κ n).fx y =
    c.ψ.f' (dot n y) * n.1 * c.θ.f (dot (tr n) y) +
      c.ψ.f (dot n y) * (c.θ.f' (dot (tr n) y) * (tr n).1) := by rw [κ_eq c h]; rfl
lemma κ_fy {n : ℝ × ℝ} (h : IsUnitV n) (y : ℝ × ℝ) : (c.κ n).fy y =
    c.ψ.f' (dot n y) * n.2 * c.θ.f (dot (tr n) y) +
      c.ψ.f (dot n y) * (c.θ.f' (dot (tr n) y) * (tr n).2) := by rw [κ_eq c h]; rfl

/-- Outside the tube of `n`. -/
def Off (L r₀ : ℝ) (n y : ℝ × ℝ) : Prop := dot y n < r₀ ∨ 3 * L / 4 < |dot y (tr n)|

lemma κ_off {n y : ℝ × ℝ} (h : IsUnitV n) (ho : Off L r₀ n y) :
    (c.κ n).f y = 0 ∧ (c.κ n).fx y = 0 ∧ (c.κ n).fy y = 0 := by
  rw [κ_f c h, κ_fx c h, κ_fy c h, dot_comm n y, dot_comm (tr n) y]
  rcases ho with ho | ho
  · rw [c.ψ0 _ ho.le, c.dψ0 _ ho]; simp
  · rw [c.θ0 _ ho.le, c.dθ0 _ ho]; simp

lemma κ_strip {n y : ℝ × ℝ} (h : IsUnitV n) (hy : r₀ + 1 < dot y n) :
    (c.κ n).f y = c.θ.f (dot y (tr n)) ∧ (c.κ n).fx y = c.θ.f' (dot y (tr n)) * (tr n).1 ∧
      (c.κ n).fy y = c.θ.f' (dot y (tr n)) * (tr n).2 := by
  rw [κ_f c h, κ_fx c h, κ_fy c h, dot_comm n y, dot_comm (tr n) y, c.ψ1 _ hy.le, c.dψ1 _ hy]
  simp

lemma ρ_f (y : ℝ × ℝ) : c.ρ.f y = 1 - c.β.f y.1 * c.β.f y.2 := by
  show 1 + -1 * (c.β.f (1 * y.1 + 0 * y.2) * c.β.f (0 * y.1 + 1 * y.2)) = _
  simp; ring

lemma ρ01 (y : ℝ × ℝ) : 0 ≤ c.ρ.f y ∧ c.ρ.f y ≤ 1 := by
  rw [ρ_f]
  have h1 := c.β01 y.1; have h2 := c.β01 y.2
  constructor
  · nlinarith
  · nlinarith [mul_nonneg h1.1 h2.1]

/-- Far from the origin. -/
def Far (L r₀ : ℝ) (y : ℝ × ℝ) : Prop :=
  4 * (r₀ + 1 + L) < |y.1| ∨ 4 * (r₀ + 1 + L) < |y.2|

lemma ρ_far {y : ℝ × ℝ} (h : Far L r₀ y) : c.ρ.f y = 1 ∧ c.ρ.fx y = 0 ∧ c.ρ.fy y = 0 := by
  have e1 : c.ρ.fx y = 0 + (0 * (c.β.f (1 * y.1 + 0 * y.2) * c.β.f (0 * y.1 + 1 * y.2)) +
    -1 * (c.β.f' (1 * y.1 + 0 * y.2) * 1 * c.β.f (0 * y.1 + 1 * y.2) +
      c.β.f (1 * y.1 + 0 * y.2) * (c.β.f' (0 * y.1 + 1 * y.2) * 0))) := rfl
  have e2 : c.ρ.fy y = 0 + (0 * (c.β.f (1 * y.1 + 0 * y.2) * c.β.f (0 * y.1 + 1 * y.2)) +
    -1 * (c.β.f' (1 * y.1 + 0 * y.2) * 0 * c.β.f (0 * y.1 + 1 * y.2) +
      c.β.f (1 * y.1 + 0 * y.2) * (c.β.f' (0 * y.1 + 1 * y.2) * 1))) := rfl
  rw [ρ_f, e1, e2]
  simp only [one_mul, zero_mul, add_zero, zero_add]
  rcases h with h | h
  · rw [c.β0 _ h.le, c.dβ0 _ h]; simp
  · rw [c.β0 _ h.le, c.dβ0 _ h]; simp

lemma ρ_zero {y : ℝ × ℝ} (h : l1 y ≤ 2 * (r₀ + 1 + L)) : c.ρ.f y = 0 := by
  unfold l1 at h
  rw [ρ_f, c.β1 _ (by linarith [abs_nonneg y.2]), c.β1 _ (by linarith [abs_nonneg y.1])]; ring

/-- Coefficient `Σ_n a(n) κ_n`. -/
noncomputable def S (V : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ) : Fld :=
  Fld.fsum (edges V) fun n => (Fld.const (a n)).mul (c.κ n)

/-- First component of the shift. -/
noncomputable def A (V : Finset (ℝ × ℝ)) (b : ℝ × ℝ) : Fld :=
  ((Fld.const b.1).mul (c.ρ.mul ((Fld.const 1).add (c.S V fun n => -n.2 ^ 2)))).add
    ((Fld.const b.2).mul (c.ρ.mul (c.S V fun n => n.1 * n.2)))
/-- Second component of the shift. -/
noncomputable def B (V : Finset (ℝ × ℝ)) (b : ℝ × ℝ) : Fld :=
  ((Fld.const b.1).mul (c.ρ.mul (c.S V fun n => n.1 * n.2))).add
    ((Fld.const b.2).mul (c.ρ.mul ((Fld.const 1).add (c.S V fun n => -n.1 ^ 2))))

variable (V : Finset (ℝ × ℝ))

lemma S_f (a) (y) : (c.S V a).f y = ∑ n ∈ edges V, a n * (c.κ n).f y := rfl
lemma S_fx (a) (y) : (c.S V a).fx y = ∑ n ∈ edges V, a n * (c.κ n).fx y :=
  Finset.sum_congr rfl fun n _ => by
    show 0 * (c.κ n).f y + a n * (c.κ n).fx y = _; ring
lemma S_fy (a) (y) : (c.S V a).fy y = ∑ n ∈ edges V, a n * (c.κ n).fy y :=
  Finset.sum_congr rfl fun n _ => by
    show 0 * (c.κ n).f y + a n * (c.κ n).fy y = _; ring

/-- Only the tube of `n` can contribute at `y`. -/
lemma S_single {n y : ℝ × ℝ} (hn : n ∈ edges V) (h : ∀ n' ∈ edges V, n' ≠ n → Off L r₀ n' y)
    (a : ℝ × ℝ → ℝ) : (c.S V a).f y = a n * (c.κ n).f y ∧ (c.S V a).fx y = a n * (c.κ n).fx y ∧
      (c.S V a).fy y = a n * (c.κ n).fy y := by
  have hz := fun n' hn' hne => c.κ_off (edge_two hn').1 (h n' hn' hne)
  rw [S_f, S_fx, S_fy]
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_eq_single_of_mem n hn fun n' h1 h2 => by rw [(hz n' h1 h2).1, mul_zero]
  · exact Finset.sum_eq_single_of_mem n hn fun n' h1 h2 => by rw [(hz n' h1 h2).2.1, mul_zero]
  · exact Finset.sum_eq_single_of_mem n hn fun n' h1 h2 => by rw [(hz n' h1 h2).2.2, mul_zero]

lemma S_off {y : ℝ × ℝ} (h : ∀ n ∈ edges V, Off L r₀ n y) (a : ℝ × ℝ → ℝ) :
    (c.S V a).f y = 0 ∧ (c.S V a).fx y = 0 ∧ (c.S V a).fy y = 0 := by
  have hz := fun n hn => c.κ_off (edge_two hn).1 (h n hn)
  rw [S_f, S_fx, S_fy]
  refine ⟨?_, ?_, ?_⟩ <;> refine Finset.sum_eq_zero fun n hn => ?_
  · rw [(hz n hn).1, mul_zero]
  · rw [(hz n hn).2.1, mul_zero]
  · rw [(hz n hn).2.2, mul_zero]

lemma A_f (b y : ℝ × ℝ) : (c.A V b).f y = b.1 * (c.ρ.f y * (1 + (c.S V fun n => -n.2 ^ 2).f y)) +
    b.2 * (c.ρ.f y * (c.S V fun n => n.1 * n.2).f y) := rfl
lemma B_f (b y : ℝ × ℝ) : (c.B V b).f y = b.1 * (c.ρ.f y * (c.S V fun n => n.1 * n.2).f y) +
    b.2 * (c.ρ.f y * (1 + (c.S V fun n => -n.1 ^ 2).f y)) := rfl

lemma A_dfar (b y : ℝ × ℝ) (h : Far L r₀ y) :
    (c.A V b).fx y = b.1 * (c.S V fun n => -n.2 ^ 2).fx y + b.2 * (c.S V fun n => n.1 * n.2).fx y ∧
    (c.A V b).fy y = b.1 * (c.S V fun n => -n.2 ^ 2).fy y + b.2 * (c.S V fun n => n.1 * n.2).fy y ∧
    (c.B V b).fx y = b.1 * (c.S V fun n => n.1 * n.2).fx y + b.2 * (c.S V fun n => -n.1 ^ 2).fx y ∧
    (c.B V b).fy y = b.1 * (c.S V fun n => n.1 * n.2).fy y +
      b.2 * (c.S V fun n => -n.1 ^ 2).fy y := by
  obtain ⟨h1, h2, h3⟩ := c.ρ_far h
  have aux : ∀ (b₁ b₂ p q x x' z z' : ℝ), p = 1 → q = 0 →
      (0 * (p * z) + b₁ * (q * z + p * z')) + (0 * (p * x) + b₂ * (q * x + p * x')) =
        b₁ * z' + b₂ * x' := by
    intro b₁ b₂ p q x x' z z' hp hq; rw [hp, hq]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (aux b.1 b.2 _ _ _ _ _ _ h1 h2).trans ?_
    show b.1 * (0 + _) + _ = _; rw [zero_add]
  · refine (aux b.1 b.2 _ _ _ _ _ _ h1 h3).trans ?_
    show b.1 * (0 + _) + _ = _; rw [zero_add]
  · refine (aux b.1 b.2 _ _ _ _ _ _ h1 h2).trans ?_
    show _ + b.2 * (0 + _) = _; rw [zero_add]
  · refine (aux b.1 b.2 _ _ _ _ _ _ h1 h3).trans ?_
    show _ + b.2 * (0 + _) = _; rw [zero_add]

/-- Away from all tubes and the origin the shift is `b` and the Jacobian is `1`. -/
lemma far_eval (b : ℝ × ℝ) {y : ℝ × ℝ} (h : Far L r₀ y) (ho : ∀ n ∈ edges V, Off L r₀ n y) :
    (c.A V b).f y = b.1 ∧ (c.B V b).f y = b.2 ∧ jac (c.A V b) (c.B V b) 1 y = 1 := by
  have hs := c.S_off V ho
  obtain ⟨d1, d2, d3, d4⟩ := c.A_dfar V b y h
  rw [(hs _).2.1, (hs _).2.1] at d1 d3
  rw [(hs _).2.2, (hs _).2.2] at d2 d4
  refine ⟨?_, ?_, ?_⟩
  · rw [A_f, (hs _).1, (hs _).1, (c.ρ_far h).1]; ring
  · rw [B_f, (hs _).1, (hs _).1, (c.ρ_far h).1]; ring
  · unfold jac; rw [d1, d2, d3, d4]; simp

/-- Only the tube of `n` is active: the value of the shift. -/
lemma one_eval (b : ℝ × ℝ) {n y : ℝ × ℝ} (hn : n ∈ edges V)
    (h : ∀ n' ∈ edges V, n' ≠ n → Off L r₀ n' y) :
    (c.A V b).f y = c.ρ.f y * (b.1 - (c.κ n).f y * dot b (tr n) * (tr n).1) ∧
    (c.B V b).f y = c.ρ.f y * (b.2 - (c.κ n).f y * dot b (tr n) * (tr n).2) := by
  have hs := c.S_single V hn h
  rw [A_f, B_f, (hs _).1, (hs _).1, (hs _).1]
  simp only [dot, tr]
  constructor <;> ring

/-- In the outer part of the tube of `n`. -/
lemma strip_eval (b : ℝ × ℝ) {n y : ℝ × ℝ} (hn : n ∈ edges V) (hf : Far L r₀ y)
    (hy : r₀ + 1 < dot y n) (h : ∀ n' ∈ edges V, n' ≠ n → Off L r₀ n' y) :
    (c.A V b).f y = b.1 - c.θ.f (dot y (tr n)) * dot b (tr n) * (tr n).1 ∧
    (c.B V b).f y = b.2 - c.θ.f (dot y (tr n)) * dot b (tr n) * (tr n).2 ∧
    jac (c.A V b) (c.B V b) 1 y = 1 - I * c.θ.f' (dot y (tr n)) * dot b (tr n) := by
  have hu := (edge_two hn).1
  have hs := c.S_single V hn h
  obtain ⟨k1, k2, k3⟩ := c.κ_strip hu hy
  obtain ⟨e1, e2⟩ := c.one_eval V b hn h
  obtain ⟨d1, d2, d3, d4⟩ := c.A_dfar V b y hf
  rw [(hs _).2.1, (hs _).2.1, k2] at d1 d3
  rw [(hs _).2.2, (hs _).2.2, k3] at d2 d4
  rw [(c.ρ_far hf).1, one_mul, k1] at e1 e2
  refine ⟨e1, e2, ?_⟩
  unfold jac; rw [d1, d2, d3, d4]
  have hu' : (n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hu
  simp only [dot, tr]
  push_cast
  linear_combination (I * c.θ.f' (y.1 * -n.2 + y.2 * n.1) * (b.1 * n.2 - b.2 * n.1)) * hu'

/-- The field constants grow linearly in `b`. -/
lemma field_bound : ∃ K ≥ 0, ∀ b : ℝ × ℝ, (c.A V b).C ≤ K * l1 b ∧ (c.B V b).C ≤ K * l1 b := by
  set F := c.ρ.mul ((Fld.const 1).add (c.S V fun n => -n.2 ^ 2))
  set G := c.ρ.mul (c.S V fun n => n.1 * n.2)
  set H := c.ρ.mul ((Fld.const 1).add (c.S V fun n => -n.1 ^ 2))
  have hF := F.C_nonneg; have hG := G.C_nonneg; have hH := H.C_nonneg
  refine ⟨4 * (F.C + G.C + H.C), by positivity, fun b => ⟨?_, ?_⟩⟩
  · show 4 * (|b.1| * F.C) + 4 * (|b.2| * G.C) ≤ _
    have h1 := abs_nonneg b.1; have h2 := abs_nonneg b.2
    unfold l1
    nlinarith [mul_nonneg h1 hG, mul_nonneg h1 hH, mul_nonneg h2 hF, mul_nonneg h2 hH]
  · show 4 * (|b.1| * G.C) + 4 * (|b.2| * H.C) ≤ _
    have h1 := abs_nonneg b.1; have h2 := abs_nonneg b.2
    unfold l1
    nlinarith [mul_nonneg h1 hF, mul_nonneg h1 hH, mul_nonneg h2 hF, mul_nonneg h2 hG]

end Cut

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

/-- Tubes that overlap at `y` coincide. -/
lemma Tube.off (T : Tube μ V L r₀) {n y : ℝ × ℝ} (hn : n ∈ edges V) (h1 : r₀ ≤ dot y n)
    (h2 : |dot y (tr n)| ≤ 2 * L) : ∀ n' ∈ edges V, n' ≠ n → Cut.Off L r₀ n' y := by
  intro n' hn' hne
  by_contra hcon
  unfold Cut.Off at hcon
  push Not at hcon
  exact T.disj n hn n' hn' (Ne.symm hne) y h1 h2 hcon.1 (by linarith [hcon.2, T.Lpos])

lemma Tube.off_or (T : Tube μ V L r₀) (y : ℝ × ℝ) :
    (∀ n ∈ edges V, Cut.Off L r₀ n y) ∨
      ∃ n ∈ edges V, ∀ n' ∈ edges V, n' ≠ n → Cut.Off L r₀ n' y := by
  by_cases h : ∀ n ∈ edges V, Cut.Off L r₀ n y
  · exact Or.inl h
  · push Not at h
    obtain ⟨n, hn, h1⟩ := h
    unfold Cut.Off at h1
    push Not at h1
    exact Or.inr ⟨n, hn, T.off hn h1.1 (by linarith [h1.2, T.Lpos])⟩

lemma reP_zz (A B : Fld) (l : ℝ) (y : ℝ × ℝ) : reP (zz A B l y) = y := by
  simp [reP, zz]
lemma imP_zz (A B : Fld) (l : ℝ) (y : ℝ × ℝ) : imP (zz A B l y) = (l * A.f y, l * B.f y) := by
  simp [imP, zz]

/-- The whole homotopy consists of good points. -/
lemma homotopy_good (hμ : ∃ r, Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (b : ℝ × ℝ) (l : ℝ)
    (y : ℝ × ℝ) : Good μ (zz (c.A V b) (c.B V b) l y) := by
  obtain ⟨r, hμ⟩ := hμ
  have hL := T.Lpos
  by_cases hy : l1 y ≤ 2 * (r₀ + 1 + L)
  · have h0 := c.ρ_zero hy
    have : zz (c.A V b) (c.B V b) l y = rc y := by
      simp only [zz, Cut.A_f, Cut.B_f, h0, rc]; simp
    rw [this]; exact good_rc hμ y
  push Not at hy
  by_cases hc : ∃ n ∈ edges V, |dot y (tr n)| < L / 2 ∧ 0 < dot y n
  · obtain ⟨n, hn, h1, h2⟩ := hc
    have hu := (edge_two hn).1
    have h3 := l1_frame hu y
    rw [abs_of_pos h2] at h3
    have h4 : r₀ + 1 < dot y n := by linarith
    have ho := T.off hn (y := y) (by linarith) (by linarith)
    have hκ : (c.κ n).f y = 1 := by rw [(c.κ_strip hu h4).1, c.θ1 _ (by linarith)]
    obtain ⟨e1, e2⟩ := c.one_eval V b hn ho
    refine T.edge n hn _ (by rw [reP_zz]; linarith) (by rw [reP_zz]; linarith) ?_
    rw [imP_zz, e1, e2, hκ]
    have hu' := tr_unit hu
    unfold IsUnitV at hu'
    simp only [dot] at hu' ⊢
    linear_combination (-(l * c.ρ.f y * (b.1 * (tr n).1 + b.2 * (tr n).2))) * hu'
  · push Not at hc
    refine T.far _ (by rw [reP_zz]; linarith [T.rpos]) fun n hn h1 => ?_
    rw [reP_zz] at h1 ⊢
    exact hc n hn h1

/-- The shift never overshoots: `|b - Φ| ≤ |b|`. -/
lemma shift_le (T : Tube μ V L r₀) (c : Cut L r₀) (b y : ℝ × ℝ) :
    ((c.A V b).f y - b.1) ^ 2 + ((c.B V b).f y - b.2) ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2 := by
  obtain ⟨h1, h2⟩ := c.ρ01 y
  have key : ∀ k : ℝ, 0 ≤ k → k ≤ 1 → ∀ m : ℝ × ℝ, IsUnitV m →
      (c.ρ.f y * (b.1 - k * dot b m * m.1) - b.1) ^ 2 +
        (c.ρ.f y * (b.2 - k * dot b m * m.2) - b.2) ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2 := by
    intro k hk hk' m hm
    set ρ := c.ρ.f y
    unfold IsUnitV at hm
    have e : (ρ * (b.1 - k * dot b m * m.1) - b.1) ^ 2 +
        (ρ * (b.2 - k * dot b m * m.2) - b.2) ^ 2 =
        (1 - ρ) ^ 2 * (b.1 ^ 2 + b.2 ^ 2) +
          ((1 - ρ + ρ * k) ^ 2 - (1 - ρ) ^ 2) * (dot b m) ^ 2 := by
      simp only [dot]
      linear_combination (ρ ^ 2 * k ^ 2 * (b.1 * m.1 + b.2 * m.2) ^ 2) * hm
    have h3 : (dot b m) ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2 := by
      have : (dot b m) ^ 2 + (b.1 * m.2 - b.2 * m.1) ^ 2 = b.1 ^ 2 + b.2 ^ 2 := by
        simp only [dot]; linear_combination (b.1 ^ 2 + b.2 ^ 2) * hm
      nlinarith [sq_nonneg (b.1 * m.2 - b.2 * m.1)]
    have h4 : 0 ≤ ρ * k := mul_nonneg h1 hk
    have h5 : ρ * k ≤ ρ := mul_le_of_le_one_right h1 hk'
    have h6 : 0 ≤ (1 - ρ + ρ * k) ^ 2 - (1 - ρ) ^ 2 := by nlinarith
    have h7 : (1 - ρ + ρ * k) ^ 2 ≤ 1 := by nlinarith
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h3 h6, sq_nonneg b.1, sq_nonneg b.2]
  rcases T.off_or y with h | ⟨n, hn, h⟩
  · have hs := c.S_off V h
    have := key 0 le_rfl zero_le_one (1, 0) (by norm_num [IsUnitV])
    rw [Cut.A_f, Cut.B_f, (hs _).1, (hs _).1, (hs _).1]
    refine le_trans (le_of_eq ?_) this
    ring
  · obtain ⟨e1, e2⟩ := c.one_eval V b hn h
    have hu := (edge_two hn).1
    rw [e1, e2]
    have h3 := c.ψ01 (dot n y); have h4 := c.θ01 (dot (tr n) y)
    refine key _ ?_ ?_ (tr n) (tr_unit hu)
    · rw [c.κ_f hu]; exact mul_nonneg h3.1 h4.1
    · rw [c.κ_f hu]; nlinarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
