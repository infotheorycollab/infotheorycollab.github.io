module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Midpoint

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] {a : J → ℂ}

def kernelG (x : ℝ) := exp (x/2) / (1 + exp x)

theorem kernelG_eq (x : ℝ) : kernelG x = (2 * cosh (x/2))⁻¹ := by
  rw [kernelG, Real.cosh_eq, exp_neg, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply mul_right_cancel₀ (show exp (x/2) + (exp (x/2))⁻¹ ≠ 0 by positivity)
  rw [inv_mul_cancel₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_add,
    mul_inv_cancel₀ (exp_pos _).ne', ← exp_add, add_halves, add_comm, one_mul]

theorem logistic_tilt {W : J → ℝ} (hw : ∀ j, 0 ≤ W j) (h : 0 < ∑ j, W j)
    (L : J → ℝ) (n : ℕ) :
    logistic W L n = partitionSum W L (1/2) ^ n *
      ∑ i : Fin n → J, mass (tilted W L (1/2)) i * kernelG (total L i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, tilted_change hw h, kernelG, mul_div_assoc', mul_assoc,
    ← exp_add, show -(1/2) * total L i + total L i/2 = 0 by ring, exp_zero, mul_one]

def walk (δ : ℝ) (g : ℝ → ℝ) (n : ℕ) :=
  (∑ k ∈ range (n+1), (n.choose k : ℝ) * g ((2*k-n)*δ)) / 2^n

theorem walk_step (δ : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    walk δ g (n+1) =
      (walk δ (fun x => g (δ+x)) n + walk δ (fun x => g (-δ+x)) n) / 2 := by
  let h (k : ℕ) := g ((2*k-((n+1:ℕ):ℝ))*δ)
  have hs : ∑ k ∈ range (n+2), ((n+1).choose k : ℝ) * h k =
      (∑ k ∈ range (n+1), (n.choose k : ℝ) * h (k+1)) +
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * h k := by
    rw [sum_range_succ']
    simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
    rw [sum_add_distrib, add_assoc]
    congr 1
    simpa [Nat.choose_succ_self] using
      ((sum_range_succ' (fun k => (n.choose k : ℝ) * h k) (n+1)).symm.trans
       (sum_range_succ (fun k => (n.choose k : ℝ) * h k) (n+1)))
  unfold walk
  rw [hs, ← add_div, div_div, pow_succ]
  have hp k : h (k+1) = g (δ + ((2*(k:ℕ)-n)*δ)) := by
    unfold h; push_cast; congr 1; ring
  have hm (k : ℕ) : h k = g (-δ + ((2*k-n)*δ)) := by
    unfold h; push_cast; congr 1; ring
  simp_rw [hp, hm]

theorem walk_expectation {q L : J → ℝ} {δ : ℝ}
    (h : ∀ f : ℝ → ℝ, ∑ j, q j * f (L j) = (f δ + f (-δ)) / 2)
    (g : ℝ → ℝ) (n : ℕ) :
    ∑ i : Fin n → J, mass q i * g (total L i) = walk δ g n := by
  induction n generalizing g with
  | zero => simp [mass, total, walk]
  | succ n ih =>
    rw [expectation_succ, sum_comm, walk_step, ← ih, ← ih, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_comm _ (mass q i), mul_assoc]
    rw [← mul_sum, h (fun x => g (x + total L i)), ← mul_add, mul_div_assoc]

variable [DecidableEq J] {A : Op J}

theorem constant_active (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef)
    (D : Spectral (relative A (sandwich (reflection a) A))) (hs : ∀ j, 0 < D.s j)
    (h : ∀ j, weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a)) j ≠ 0 → D.s j = 1) :
    Commute (ket a) A := by
  let S := CFC.sqrt A
  let u := S *ᵥ a
  let K := relative A (sandwich (reflection a) A)
  have he : K⁻¹ *ᵥ u = u := by
    have hx : D.Uᴴ *ᵥ (K⁻¹ *ᵥ u) = D.Uᴴ *ᵥ u := by
      funext j
      rw [D.coordinate_inverse (relative_pd hA (reflection_pd ha hA)) hs]
      by_cases hz : (D.Uᴴ *ᵥ u) j = 0
      · simp [hz]
      · have hj : D.s j = 1 := h j (by change weights (D.Uᴴ *ᵥ u) j ≠ 0; simp [weights, hz])
        simp [hj]
    have hk := congrArg (fun v => D.U *ᵥ v) hx
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, D.right, one_mul, one_mulVec] using hk
  have hx : A *ᵥ a = quad A a • a := by
    have hv : S *ᵥ (K⁻¹ *ᵥ u) = S *ᵥ u := congrArg (fun v => S *ᵥ v) he
    unfold K u S at hv
    rw [relative_inverse_action ha hA, mulVec_sub, mulVec_smul, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (sqrt_pd hA).isUnit), one_mulVec,
      mulVec_mulVec, CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg] at hv
    funext j
    have hk := congrFun hv j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linear_combination -hk / 2
  have hk : star a ᵥ* A = quad A a • star a := by
    have hh := congrArg star hx
    rwa [star_mulVec, hA.isHermitian.eq, star_smul, quad_real hA.posSemidef, Complex.star_def,
      Complex.conj_ofReal, ← quad_real hA.posSemidef] at hh
  change ket a * A = A * ket a
  rw [ket, vecMulVec_mul, mul_vecMulVec, hx, hk, vecMulVec_smul, smul_vecMulVec]

omit [DecidableEq J] in
theorem reciprocal_tilt {s W : J → ℝ} {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (h : ∀ f : ℝ → ℝ, ∑ j, W j * f (s j) = p / (t + 1) * (t * f t + f t⁻¹))
    (g : ℝ → ℝ) :
    ∑ j, tilted W (log ∘ s) (1/2) j * g (log (s j)) = (g (log t) + g (-log t)) / 2 := by
  have he : t * exp (-(1/2) * log t) = exp ((1/2) * log t) := by
    conv_lhs => lhs; rw [← exp_log ht]
    rw [← exp_add]; congr 1; ring
  simp only [tilted, Function.comp_apply, div_mul_eq_mul_div, ← sum_div]
  simp_rw [mul_assoc]
  have hd : partitionSum W (log ∘ s) (1/2) =
      p / (t+1) * (t * exp (-(1/2) * log t) + exp (-(1/2) * log t⁻¹)) :=
    h (fun x => exp (-(1/2) * log x))
  rw [h (fun x => exp (-(1/2) * log x) * g (log x)), hd, log_inv, neg_mul_neg, he,
    ← mul_assoc t, he]
  field_simp
  ring

/-- In any dimension the tilted spectral law reduces to a fair two-point law
if the reflection pair does not commute with the anchor. -/
theorem reflection_walk (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hle : A ≤ 1)
    (hc : ¬Commute (ket a) A) :
    let B := sandwich (reflection a) A
    let ρ := pair A B
    let D := spectral (relative_pd hA (reflection_pd ha hA)).posSemidef
    let W := weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))
    let L := log ∘ D.s
    ∃ δ : ℝ, 0 < δ ∧
      (∀ g : ℝ → ℝ, ∑ j, tilted W L (1/2) j * g (L j) = (g δ + g (-δ))/2) ∧ ∀ n : ℕ,
      exp (n * exponentInf (harmonic a ρ)) * harmonic a ρ n = walk δ kernelG n := by
  let B := sandwich (reflection a) A
  let ρ := pair A B
  have hb := reflection_pd ha hA
  let D := spectral (relative_pd hA hb).posSemidef
  let W := weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))
  let L := log ∘ D.s
  have hs : ∀ j, 0 < D.s j := (relative_pd hA hb).eigenvalues_pos
  obtain ⟨t, ht, _, hh, hk⟩ := reciprocal_choice ha hA D hs
  have hp := Q_positive hA ha
  have hw : 0 < ∑ j, W j := (relative_weight_sums ha hA D hs).1.symm ▸ hp
  have hn : log t ≠ 0 := by
    intro he
    have hi : t = 1 := by rw [← exp_log ht, he, exp_zero]
    apply hc (constant_active ha hA D hs ?_)
    intro j hj
    simpa [hi] using hh j hj
  have ht' (g : ℝ → ℝ) : ∑ j, tilted W L (1/2) j * g (L j) = (g |log t| + g (-|log t|))/2 := by
    rw [show ∑ j, tilted W L (1/2) j * g (L j) = (g (log t) + g (-log t))/2
      from reciprocal_tilt hp ht hk g]
    rcases le_total 0 (log t) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_neg, add_comm]
  refine ⟨|log t|, abs_pos.mpr hn, ht', fun n => ?_⟩
  have he : exponentInf (harmonic a ρ) = -log (partitionSum W L (1/2)) :=
    (reflection_formula ha hA hle).1.trans
      (congrArg (fun x => -log x) (geometric_partition hA hb a _))
  have ho : harmonic a ρ = logistic W L := pair_logistic hA hb a
  have hw' : ∀ j, 0 ≤ W j := fun _ => sq_nonneg _
  have hz := partition_pos hw' hw L (1/2)
  change exp (n * exponentInf (harmonic a ρ)) * harmonic a ρ n = _
  rw [he, ho, logistic_tilt hw' hw, mul_neg, exp_neg, exp_nat_mul, exp_log hz,
    inv_mul_cancel_left₀ (pow_ne_zero _ hz.ne')]
  exact walk_expectation ht' _ _

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
