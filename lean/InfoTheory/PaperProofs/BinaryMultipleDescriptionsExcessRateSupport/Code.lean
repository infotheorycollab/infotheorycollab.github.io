import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.CellTest

/-!
# Length-`n` codes; Lemma 2 (joint budget) and Lemma 3 (posterior replacement)

A length-`n` two-description code for the fair binary source has encoders `f₁, f₂` into
`Fin K₁, Fin K₂` and decoders `g₁, g₂, g₀`.  `PM` is the law of `M = (M₁, M₂)` under the uniform
source; `Tk m` is the law of `Xⁿ` given `M = m` (uniform on the fibre); `xi i m = E[X_i | M = m]`
(signs).  Distortions are average Hamming error frequencies.

* `budget` (Lemma 2): `ω, z ≥ 0`, `z ≤ h(d')` and `ω + z ≤ ρ₁ + ρ₂ - 1 + h(d')` in bits, where
  `ω = I(M₁;M₂)/n` and `z = (1/n) Σ_i E D(P_{X_i|M} ‖ β_{d'}(Y_{0,i}))`.
* `replacement` (Lemma 3): `‖e‖² ≤ 2 ln 2 · z` and
  `d̄₁ + d̄₂ = 2d' + A' d_Y - ⟨e, (A+B)/2⟩` with `e = E[Xⁿ|M] - A' Y₀`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- A length-`n` two-description code with message sets `Fin K₁`, `Fin K₂`. -/
structure MDCode (n K1 K2 : ℕ) where
  f1 : (Fin n → Bool) → Fin K1
  f2 : (Fin n → Bool) → Fin K2
  g1 : Fin K1 → Fin n → Bool
  g2 : Fin K2 → Fin n → Bool
  g0 : Fin K1 → Fin K2 → Fin n → Bool

namespace MDCode

variable {n K1 K2 : ℕ} (C : MDCode n K1 K2)

/-- The pair of messages. -/
def enc (x : Fin n → Bool) : Fin K1 × Fin K2 := (C.f1 x, C.f2 x)

/-- Law of `M`. -/
noncomputable def PM : Fin K1 × Fin K2 → ℝ := push C.enc (unifN n)

/-- Fibre size. -/
noncomputable def cnt (m : Fin K1 × Fin K2) : ℝ := ∑ x, if C.enc x = m then (1 : ℝ) else 0

/-- Law of `Xⁿ` given `M = m`. -/
noncomputable def Tk (m : Fin K1 × Fin K2) (x : Fin n → Bool) : ℝ :=
  if C.cnt m = 0 then (1 / 2 : ℝ) ^ n else if C.enc x = m then 1 / C.cnt m else 0

/-- `E[X_i | M = m]` (signs). -/
noncomputable def xi (i : Fin n) (m : Fin K1 × Fin K2) : ℝ := ∑ x, C.Tk m x * sg (x i)

/-- Side and central reconstructions, as signs. -/
def Asg (i : Fin n) (m : Fin K1 × Fin K2) : ℝ := sg (C.g1 m.1 i)
def Bsg (i : Fin n) (m : Fin K1 × Fin K2) : ℝ := sg (C.g2 m.2 i)
def Ysg (i : Fin n) (m : Fin K1 × Fin K2) : ℝ := sg (C.g0 m.1 m.2 i)

/-- Average error frequencies `d̄₀, d̄₁, d̄₂`. -/
noncomputable def dist0 : ℝ :=
  (∑ i, ∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g0 (C.f1 x) (C.f2 x) i)) / n
noncomputable def dist1 : ℝ := (∑ i, ∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g1 (C.f1 x) i)) / n
noncomputable def dist2 : ℝ := (∑ i, ∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g2 (C.f2 x) i)) / n

/-- `d_Y = (1/n) Σ_i (P(Y₀ᵢ ≠ Aᵢ) + P(Y₀ᵢ ≠ Bᵢ))`. -/
noncomputable def dY : ℝ :=
  (∑ i, ∑ m, C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i) + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i))) / n

/-- The reference reverse channel `β_{d'}(y)`: mass `1 - d'` on `y`. -/
noncomputable def beta (d' : ℝ) (y : Bool) (b : Bool) : ℝ := if b = y then 1 - d' else d'

/-- `z` in nats (times `ln 2` it is the paper's `z` in bits). -/
noncomputable def zN (d' : ℝ) : ℝ :=
  (∑ i, ∑ m, C.PM m * klN (coordLaw (C.Tk m) i) (beta d' (C.g0 m.1 m.2 i))) / n

/-- `ω` in nats. -/
noncomputable def ωN : ℝ := MI C.PM / n

/-- `e = E[Xⁿ|M] - A' Y₀`. -/
noncomputable def err (d' : ℝ) (i : Fin n) (m : Fin K1 × Fin K2) : ℝ :=
  C.xi i m - (1 - 2 * d') * C.Ysg i m

lemma unifN_pos (x : Fin n → Bool) : 0 < unifN n x := by unfold unifN; positivity

lemma unifN_isLaw : IsLaw (unifN n) :=
  ⟨fun x => (unifN_pos x).le, by
    unfold unifN; rw [Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]⟩

lemma PM_eq (m : Fin K1 × Fin K2) : C.PM m = C.cnt m * (1 / 2 : ℝ) ^ n := by
  unfold PM push cnt unifN; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

lemma cnt_nonneg (m) : 0 ≤ C.cnt m := Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

lemma cnt_pos (x : Fin n → Bool) : 0 < C.cnt (C.enc x) := by
  unfold cnt
  have := Finset.single_le_sum (f := fun x' => if C.enc x' = C.enc x then (1 : ℝ) else 0)
    (fun x' _ => by split_ifs <;> norm_num) (Finset.mem_univ x)
  simp only [if_true] at this
  linarith

lemma PM_isLaw : IsLaw C.PM := push_isLaw _ _ unifN_isLaw

lemma PM_mul_Tk (m x) : C.PM m * C.Tk m x = if C.enc x = m then (1 / 2 : ℝ) ^ n else 0 := by
  rw [PM_eq]; unfold Tk
  by_cases h0 : C.cnt m = 0
  · have : C.enc x ≠ m := fun h => by have := C.cnt_pos x; rw [h, h0] at this; exact lt_irrefl _ this
    simp [h0, this]
  · simp only [h0, if_false]
    split_ifs
    · field_simp
    · simp

lemma Tk_nonneg (m x) : 0 ≤ C.Tk m x := by
  unfold Tk; split_ifs
  · positivity
  · exact div_nonneg zero_le_one (C.cnt_nonneg m)
  · exact le_rfl

lemma Tk_isLaw (m) : IsLaw (C.Tk m) := by
  refine ⟨C.Tk_nonneg m, ?_⟩
  unfold Tk
  by_cases h0 : C.cnt m = 0
  · simp only [h0, if_true]; exact unifN_isLaw.2
  · simp only [h0, if_false]
    have : ∑ x, (if C.enc x = m then 1 / C.cnt m else 0) = C.cnt m * (1 / C.cnt m) := by
      unfold cnt; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [this]; field_simp

/-- Disintegration of the uniform source along `M`. -/
lemma disint (F : (Fin n → Bool) → Fin K1 × Fin K2 → ℝ) :
    ∑ x, (1 / 2 : ℝ) ^ n * F x (C.enc x) = ∑ m, C.PM m * ∑ x, C.Tk m x * F x m := by
  simp_rw [Finset.mul_sum, ← mul_assoc, PM_mul_Tk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (C.enc x)]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · simp

lemma chan_Tk : chan C.Tk C.PM = unifN n := by
  funext x
  have := C.disint (fun x' _ => if x' = x then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  unfold chan unifN; rw [this]

lemma xi_abs_le (i m) : |C.xi i m| ≤ 1 := by
  unfold xi
  calc |∑ x, C.Tk m x * sg (x i)| ≤ ∑ x, |C.Tk m x * sg (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, C.Tk m x := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (C.Tk_nonneg m x)]
        cases x i <;> simp [sg]
    _ = 1 := (C.Tk_isLaw m).2

lemma ind_sg (x y : Bool) : ind x y = (1 - sg x * sg y) / 2 := by
  cases x <;> cases y <;> norm_num [ind, sg]

lemma sum_Tk_ind (m) (i : Fin n) (b : Bool) :
    ∑ x, C.Tk m x * ind (x i) b = (1 - C.xi i m * sg b) / 2 := by
  have hl := (C.Tk_isLaw m).2
  have : ∀ x, C.Tk m x * ind (x i) b = C.Tk m x / 2 - (C.Tk m x * sg (x i)) * (sg b / 2) := by
    intro x; rw [ind_sg]; ring
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hl]
  unfold xi; ring

lemma sum_split_aux (n : ℕ) (hn : (n : ℝ) ≠ 0) (a b S E : Fin n → ℝ) (c e : ℝ)
    (h : ∀ i, a i + b i = c + (e * S i - E i)) :
    (∑ i, a i) / n + (∑ i, b i) / n = c + e * ((∑ i, S i) / n) - (∑ i, E i) / n := by
  have hs : ∑ i, a i + ∑ i, b i = n * c + e * ∑ i, S i - ∑ i, E i := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← add_div, hs]
  field_simp

/-- **Lemma 3 (posterior replacement), identity.** -/
theorem replacement_identity (hn : 0 < n) (d' : ℝ) :
    C.dist1 + C.dist2 = 2 * d' + (1 - 2 * d') * C.dY
      - (∑ i, ∑ m, C.PM m * (C.err d' i m * ((C.Asg i m + C.Bsg i m) / 2))) / n := by
  have h1 : ∀ i, ∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g1 (C.f1 x) i)
      = ∑ m, C.PM m * ((1 - C.xi i m * C.Asg i m) / 2) := by
    intro i
    rw [show (∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g1 (C.f1 x) i)) = _
        from C.disint (fun x (m : Fin K1 × Fin K2) => ind (x i) (C.g1 m.1 i))]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact C.sum_Tk_ind m i _
  have h2 : ∀ i, ∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g2 (C.f2 x) i)
      = ∑ m, C.PM m * ((1 - C.xi i m * C.Bsg i m) / 2) := by
    intro i
    rw [show (∑ x, (1 / 2 : ℝ) ^ n * ind (x i) (C.g2 (C.f2 x) i)) = _
        from C.disint (fun x (m : Fin K1 × Fin K2) => ind (x i) (C.g2 m.2 i))]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact C.sum_Tk_ind m i _
  have hPM := C.PM_isLaw.2
  have key : ∀ i, (∑ m, C.PM m * ((1 - C.xi i m * C.Asg i m) / 2)
      + ∑ m, C.PM m * ((1 - C.xi i m * C.Bsg i m) / 2))
      = 2 * d' + ((1 - 2 * d') * ∑ m, C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
          + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i))
        - ∑ m, C.PM m * (C.err d' i m * ((C.Asg i m + C.Bsg i m) / 2))) := by
    intro i
    have hm : ∀ m, C.PM m * ((1 - C.xi i m * C.Asg i m) / 2)
        + C.PM m * ((1 - C.xi i m * C.Bsg i m) / 2)
        = 2 * d' * C.PM m + ((1 - 2 * d') * (C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
          + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)))
          - C.PM m * (C.err d' i m * ((C.Asg i m + C.Bsg i m) / 2))) := by
      intro m; simp only [ind_sg, err, Asg, Bsg, Ysg]; ring
    have e1 : ∑ m, 2 * d' * C.PM m = 2 * d' := by rw [← Finset.mul_sum, hPM, mul_one]
    have e2 : ∑ m, (1 - 2 * d') * (C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
          + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)))
        = (1 - 2 * d') * ∑ m, C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
          + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)) := by rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ => hm m, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, e1, e2]
  unfold dist1 dist2 dY
  simp_rw [h1, h2]
  exact sum_split_aux n (by positivity) _ _ _ _ _ _ key

end MDCode

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
