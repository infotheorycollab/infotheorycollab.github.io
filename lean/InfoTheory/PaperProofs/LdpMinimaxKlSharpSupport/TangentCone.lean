import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LowerMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ExperimentProduct

/-!
# Nuisance elimination on the tangent cone and the converse `C(Q) ≤ liminf √N R_N(Q_N)`
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

/-- Tangent cone of the simplex at `p`: zero-sum directions, nonnegative on the zero set. -/
abbrev TCone (p : Fin k → ℝ) :=
  {b : Fin k → ℝ // ∑ i, b i = 0 ∧ ∀ i ∈ zeroSet p, 0 ≤ b i}

/-- Minimax risk of the limiting Gaussian experiment on the tangent cone. -/
noncomputable def coneV (R : Matrix (Fin k) (Fin k) ℝ) (p : Fin k → ℝ) : ℝ≥0∞ :=
  mmx (fun b : TCone p => gN (Rᵀ *ᵥ b.1) 1) (fun b (i : zeroSet p) => b.1 i)

lemma quad_le_abs_sum (P : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    v ⬝ᵥ P *ᵥ v ≤ (∑ i, ∑ j, |P i j|) * ∑ i, v i ^ 2 := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_product', ← Finset.sum_product']
  have : ∀ i j, v i * (P i j * v j) ≤ ∑ l, |P i j| * v l ^ 2 := by
    intro i j
    have h1 : |v i * v j| ≤ ∑ l, v l ^ 2 := by
      have a1 : v i ^ 2 ≤ ∑ l, v l ^ 2 :=
        Finset.single_le_sum (f := fun l => v l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have a2 : v j ^ 2 ≤ ∑ l, v l ^ 2 :=
        Finset.single_le_sum (f := fun l => v l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v i - v j), sq_nonneg (v i + v j)]
    calc v i * (P i j * v j) = P i j * (v i * v j) := by ring
      _ ≤ |P i j * (v i * v j)| := le_abs_self _
      _ = |P i j| * |v i * v j| := abs_mul _ _
      _ ≤ |P i j| * ∑ l, v l ^ 2 := by gcongr
      _ = _ := Finset.mul_sum _ _ _
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, v i * (P i j * v j) ≤ ∑ i, ∑ j, ∑ l, |P i j| * v l ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j
    _ = ∑ i, ∑ l, ∑ j, |P i j| * v l ^ 2 := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

section Nuisance
variable {p : Fin k → ℝ} (j₀ : Fin k)

/-- Embedding of rare directions, balancing with the anchor `j₀`. -/
def rareB (p : Fin k → ℝ) (j₀ : Fin k) : Matrix (Fin k) (zeroSet p) ℝ := fun i z =>
  (if i = z then 1 else 0) - (if i = j₀ then 1 else 0)

open Classical in
/-- Nuisance directions `e_c - e_{j₀}` for common coordinates `c`. -/
noncomputable def nuisJ (p : Fin k → ℝ) (j₀ : Fin k) : Matrix (Fin k) (Fin k) ℝ := fun i c =>
  if c ∈ zeroSet p then 0 else (if i = c then 1 else 0) - (if i = j₀ then 1 else 0)

lemma rareB_mulVec_sum (u : zeroSet p → ℝ) : ∑ i, (rareB p j₀ *ᵥ u) i = 0 := by
  simp only [mulVec, dotProduct, rareB]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]; simp

lemma nuisJ_mulVec_sum (u : Fin k → ℝ) : ∑ i, (nuisJ p j₀ *ᵥ u) i = 0 := by
  simp only [mulVec, dotProduct, nuisJ]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [← Finset.sum_mul]
  split_ifs
  · simp
  · rw [Finset.sum_sub_distrib]; simp

variable {j₀}

lemma rareB_mulVec_rare (hj : j₀ ∉ zeroSet p) (u : zeroSet p → ℝ) (z : zeroSet p) :
    (rareB p j₀ *ᵥ u) z = u z := by
  have hz : (z : Fin k) ≠ j₀ := fun h => hj (h ▸ z.2)
  simp only [mulVec, dotProduct, rareB, if_neg hz, sub_zero]
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ h; rw [if_neg fun h' => h (Subtype.ext h'.symm), zero_mul]
  · simp

lemma nuisJ_mulVec_rare (hj : j₀ ∉ zeroSet p) (u : Fin k → ℝ) (z : zeroSet p) :
    (nuisJ p j₀ *ᵥ u) z = 0 := by
  have hz : (z : Fin k) ≠ j₀ := fun h => hj (h ▸ z.2)
  simp only [mulVec, dotProduct, nuisJ, if_neg hz, sub_zero]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h1 h2
  · simp
  · exact absurd (h2 ▸ z.2) h1
  · simp

/-- The dominated-covariance inequality behind nuisance elimination. -/
lemma nuisance_psd {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.PosDef) (hP1 : P *ᵥ 1 = p)
    (hj : j₀ ∉ zeroSet p) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ σ : ℝ, (P + (σ • nuisJ p j₀) * (σ • nuisJ p j₀)ᵀ - rareB p j₀ *
      ((1 - κ) • P.submatrix (fun i : zeroSet p => (i : Fin k)) fun i : zeroSet p => (i : Fin k)) *
      (rareB p j₀)ᵀ).PosSemidef := by
  set C := P.submatrix (fun i : zeroSet p => (i : Fin k)) fun i : zeroSet p => (i : Fin k)
  set Λ := ∑ i, ∑ j, |P i j|
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hτ : 0 ≤ Λ * (1 / κ - 1) := mul_nonneg hΛ (by rw [sub_nonneg, le_div_iff₀ hκ]; linarith)
  refine ⟨Real.sqrt (Λ * (1 / κ - 1)), ?_⟩
  set σ := Real.sqrt (Λ * (1 / κ - 1))
  have hσ : σ * σ = Λ * (1 / κ - 1) := Real.mul_self_sqrt hτ
  have hPt : Pᵀ = P := by
    have := hP.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hCt : Cᵀ = C := by simp only [C, transpose_submatrix, hPt]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, transpose_smul,
      hPt, hCt, Matrix.mul_assoc]
  rw [star_trivial]
  let t := x j₀
  let y : Fin k → ℝ := fun i => if i ∈ zeroSet p then x i - t else 0
  let v : Fin k → ℝ := fun i => if i ∈ zeroSet p then 0 else x i - t
  let u : Fin k → ℝ := fun i => t + y i
  have hxuv : x = u + v := by
    funext i; simp only [u, v, y, Pi.add_apply]; split_ifs <;> ring
  have hBx : (rareB p j₀)ᵀ *ᵥ x = fun z : zeroSet p => x z - t := by
    funext z
    simp only [mulVec, dotProduct, transpose_apply, rareB, sub_mul, Finset.sum_sub_distrib]
    simp [t]
  have hJx : (nuisJ p j₀)ᵀ *ᵥ x = v := by
    funext c
    simp only [mulVec, dotProduct, transpose_apply, nuisJ, v]
    split_ifs
    · simp
    · simp only [sub_mul, Finset.sum_sub_distrib]; simp [t]
  have quad : ∀ {m : Type} [Fintype m] (B : Matrix (Fin k) m ℝ) (D : Matrix m m ℝ),
      x ⬝ᵥ (B * D * Bᵀ) *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ D *ᵥ (Bᵀ *ᵥ x) := by
    intro m _ B D
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x B, ← mulVec_transpose]
  have h1 : x ⬝ᵥ (P + (σ • nuisJ p j₀) * (σ • nuisJ p j₀)ᵀ - rareB p j₀ * ((1 - κ) • C) *
      (rareB p j₀)ᵀ) *ᵥ x = x ⬝ᵥ P *ᵥ x + σ * σ * ∑ i, v i ^ 2 -
        (1 - κ) * ((fun z : zeroSet p => x z - t) ⬝ᵥ C *ᵥ fun z : zeroSet p => x z - t) := by
    rw [sub_mulVec, dotProduct_sub, add_mulVec, dotProduct_add, quad (rareB p j₀), hBx,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    have := quad (σ • nuisJ p j₀) 1
    rw [Matrix.mul_one, one_mulVec, transpose_smul, smul_mulVec, hJx] at this
    rw [transpose_smul, this, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, dotProduct, sq]; ring
  -- `uᵀ P u ≥ yᵀ C y`
  have hyC : y ⬝ᵥ P *ᵥ y = (fun z : zeroSet p => x z - t) ⬝ᵥ C *ᵥ fun z : zeroSet p => x z - t := by
    have hs : ∀ f : Fin k → ℝ, ∑ i, y i * f i = ∑ z : zeroSet p, (x z - t) * f z := by
      intro f
      rw [Finset.sum_coe_sort (zeroSet p) (fun i => (x i - t) * f i)]
      simp only [y, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [dotProduct]
    rw [hs]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    simp only [mulVec, dotProduct, C, submatrix_apply]
    calc _ = ∑ i, y i * P z i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := by rw [hs]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hu : u ⬝ᵥ P *ᵥ u = t ^ 2 * ∑ i, p i + y ⬝ᵥ P *ᵥ y := by
    have hue : u = t • (1 : Fin k → ℝ) + y := by funext i; simp [u]
    have hyp : y ⬝ᵥ p = 0 := by
      simp only [dotProduct, y]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hi
      · rw [mem_zeroSet.mp hi, mul_zero]
      · exact zero_mul _
    have h1p : (1 : Fin k → ℝ) ⬝ᵥ p = ∑ i, p i := by simp [dotProduct]
    have hcross : (1 : Fin k → ℝ) ⬝ᵥ P *ᵥ y = 0 := by
      rw [posDef_symm_dot hP.isHermitian, hP1, hyp]
    rw [hue, mulVec_add, mulVec_smul, hP1, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hyp, h1p, hcross]
    simp only [smul_eq_mul]; ring
  have hpsum : 0 ≤ ∑ i, p i := by
    have h := hP.posSemidef.dotProduct_mulVec_nonneg (1 : Fin k → ℝ)
    rw [star_trivial, hP1] at h; simpa [dotProduct] using h
  have hv := quad_le_abs_sum P v
  -- completing the square
  have hsq : 0 ≤ (κ • u + v) ⬝ᵥ P *ᵥ (κ • u + v) := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (κ • u + v)
  have hexp : (κ • u + v) ⬝ᵥ P *ᵥ (κ • u + v) =
      κ * (x ⬝ᵥ P *ᵥ x - (1 - κ) * (u ⬝ᵥ P *ᵥ u) + (1 / κ - 1) * (v ⬝ᵥ P *ᵥ v)) := by
    have hvu : v ⬝ᵥ P *ᵥ u = u ⬝ᵥ P *ᵥ v := posDef_symm_dot hP.isHermitian _ _
    rw [hxuv]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvu]
    field_simp; ring
  rw [hexp] at hsq
  have h3 := nonneg_of_mul_nonneg_right hsq hκ
  have h4 : (1 / κ - 1) * (v ⬝ᵥ P *ᵥ v) ≤ (1 / κ - 1) * (Λ * ∑ i, v i ^ 2) :=
    mul_le_mul_of_nonneg_left hv (by rw [sub_nonneg, le_div_iff₀ hκ]; linarith)
  have h5 : 0 ≤ (1 - κ) * (t ^ 2 * ∑ i, p i) :=
    mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hpsum)
  rw [h1, hσ, ← hyC]
  rw [hu] at h3
  nlinarith

end Nuisance
end InfoTheory.PaperProofs.LdpMinimaxKlSharp
