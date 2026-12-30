import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# Lemma 3: Row-Rescaled M-Matrix Perturbation (`lem:m-matrix`)

Self-contained finite-dimensional proof of the row-rescaled M-matrix perturbation
bound for `M = L + U` (and its transpose `Mᵀ = Lᵀ + Uᵀ`).
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

section ForwardSubstitution

variable {m : ℕ}

/-- Forward substitution solving `A *ᵥ x = b` for a lower-triangular matrix `A`
with nonzero diagonal entries. Defined by strong recursion on `j.1`. -/
noncomputable def fwdSolveAux (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    ∀ k : ℕ, k < m → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec hk =>
    (b ⟨k, hk⟩ - ∑ i : Fin m,
      if h : i.1 < k then A ⟨k, hk⟩ i * rec i.1 h (lt_trans h hk) else 0) /
    A ⟨k, hk⟩ ⟨k, hk⟩

noncomputable def fwdSolve (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (j : Fin m) : ℝ :=
  fwdSolveAux A b j.1 j.2

lemma fwdSolve_eq (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (j : Fin m) :
    fwdSolve A b j =
      (b j - ∑ i : Fin m, if i.1 < j.1 then A j i * fwdSolve A b i else 0) / A j j := by
  unfold fwdSolve fwdSolveAux
  rw [WellFounded.fix_eq]
  congr 2

/-- For lower-triangular `A` with nonzero diagonal, `A *ᵥ (fwdSolve A b) = b`. -/
lemma mulVec_fwdSolve (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hlower : ∀ j i : Fin m, j.1 < i.1 → A j i = 0)
    (hdiag : ∀ j : Fin m, A j j ≠ 0) :
    A.mulVec (fwdSolve A b) = b := by
  ext j
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∑ i : Fin m, A j i * fwdSolve A b i =
      A j j * fwdSolve A b j +
        ∑ i : Fin m, if i.1 < j.1 then A j i * fwdSolve A b i else 0 := by
    have hsingle : A j j * fwdSolve A b j =
        ∑ i : Fin m, if j = i then A j i * fwdSolve A b i else 0 := by simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
      simp [hne, hlt]
    · have hjeq : j = i := Fin.ext heq.symm
      subst hjeq
      simp
    · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hgt
      have hnotlt : ¬ i.1 < j.1 := not_lt.mpr hgt.le
      simp [hne, hnotlt, hlower j i hgt]
  rw [hsplit, fwdSolve_eq]
  have hd := hdiag j
  field_simp [hd]
  ring

/-- `fwdSolve A` is linear in `b`. -/
lemma fwdSolve_add (A : Matrix (Fin m) (Fin m) ℝ) (b₁ b₂ : Fin m → ℝ) :
    ∀ j : Fin m, fwdSolve A (b₁ + b₂) j = fwdSolve A b₁ j + fwdSolve A b₂ j := by
  intro j
  induction hj : j.1 using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    rw [fwdSolve_eq, fwdSolve_eq, fwdSolve_eq]
    have hsum : (∑ i : Fin m, if i.1 < j.1 then A j i * fwdSolve A (b₁ + b₂) i else 0) =
        (∑ i : Fin m, if i.1 < j.1 then A j i * fwdSolve A b₁ i else 0) +
        (∑ i : Fin m, if i.1 < j.1 then A j i * fwdSolve A b₂ i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [ih i.1 (hj ▸ h) i rfl]; ring
      · simp
    rw [hsum, Pi.add_apply]
    ring

lemma fwdSolve_smul (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (b : Fin m → ℝ) :
    ∀ j : Fin m, fwdSolve A (c • b) j = c * fwdSolve A b j := by
  intro j
  induction hj : j.1 using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    rw [fwdSolve_eq, fwdSolve_eq]
    have hsum : (∑ i : Fin m, if i.1 < j.1 then A j i * fwdSolve A (c • b) i else 0) =
        c * (∑ i : Fin m, if i.1 < j.1 then A j i * fwdSolve A b i else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [ih i.1 (hj ▸ h) i rfl]; ring
      · simp
    rw [hsum, Pi.smul_apply, smul_eq_mul]
    ring

/-- If `A` has positive diagonal and nonpositive strict lower triangle, and `b ≥ 0`,
then `fwdSolve A b ≥ 0`. -/
lemma fwdSolve_nonneg (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hdiag : ∀ j : Fin m, 0 < A j j)
    (hoff : ∀ j i : Fin m, i.1 < j.1 → A j i ≤ 0)
    (hb : ∀ j : Fin m, 0 ≤ b j) :
    ∀ j : Fin m, 0 ≤ fwdSolve A b j := by
  intro j
  induction hj : j.1 using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    rw [fwdSolve_eq]
    refine div_nonneg ?_ (hdiag j).le
    have hsum : ∑ i : Fin m, (if i.1 < j.1 then A j i * fwdSolve A b i else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      split_ifs with h
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff j i h) (ih i.1 (hj ▸ h) i rfl)
      · exact le_rfl
    linarith [hb j]

/-- If `A` has positive diagonal and nonpositive strict lower triangle, and `b > 0`,
then `fwdSolve A b > 0`. -/
lemma fwdSolve_pos (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hdiag : ∀ j : Fin m, 0 < A j j)
    (hoff : ∀ j i : Fin m, i.1 < j.1 → A j i ≤ 0)
    (hb : ∀ j : Fin m, 0 < b j) :
    ∀ j : Fin m, 0 < fwdSolve A b j := by
  intro j
  have hnn := fwdSolve_nonneg A b hdiag hoff (fun i => (hb i).le)
  rw [fwdSolve_eq]
  refine div_pos ?_ (hdiag j)
  have hsum : ∑ i : Fin m, (if i.1 < j.1 then A j i * fwdSolve A b i else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    split_ifs with h
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff j i h) (hnn i)
    · exact le_rfl
  linarith [hb j]

/-- Matrix representation of `fwdSolve A`: `fwdInv A j k = fwdSolve A (Pi.single k 1) j`. -/
noncomputable def fwdInv (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k => fwdSolve A (Pi.single k 1) j

lemma fwdInv_mulVec (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    (fwdInv A).mulVec b = fwdSolve A b := by
  ext j
  induction hj : j.1 using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    simp only [Matrix.mulVec, dotProduct, fwdInv]
    have hlin : ∀ (S : Finset (Fin m)),
        ∑ r ∈ S, fwdSolve A (Pi.single (M := fun _ : Fin m => ℝ) r 1) j * b r =
          fwdSolve A (fun x => ∑ r ∈ S, b r * Pi.single (M := fun _ : Fin m => ℝ) r (1 : ℝ) x) j := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        have hz : ∀ j' : Fin m, fwdSolve A (fun _ => 0) j' = 0 := by
          intro j'
          induction hj' : j'.1 using Nat.strong_induction_on generalizing j' with
          | _ k' ih' =>
            rw [fwdSolve_eq]
            have : (∑ i : Fin m, if i.1 < j'.1 then A j' i * fwdSolve A (fun _ => 0) i else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by
                split_ifs with h
                · rw [ih' i.1 (hj' ▸ h) i rfl, mul_zero]
                · rfl
            rw [this]; simp
        exact (hz j).symm
      | cons a s ha ihs =>
        rw [Finset.sum_cons, ihs]
        have heq : (fun x : Fin m => ∑ r ∈ Finset.cons a s ha, b r * Pi.single (M := fun _ : Fin m => ℝ) r (1 : ℝ) x) =
            (b a • Pi.single (M := fun _ : Fin m => ℝ) a (1 : ℝ)) +
            (fun x : Fin m => ∑ r ∈ s, b r * Pi.single (M := fun _ : Fin m => ℝ) r (1 : ℝ) x) := by
          ext x; simp [Finset.sum_insert ha]
        rw [heq, fwdSolve_add, fwdSolve_smul]
        ring
    rw [hlin Finset.univ]
    congr 1
    ext x
    simp [Pi.single_apply]

lemma mul_fwdInv (A : Matrix (Fin m) (Fin m) ℝ)
    (hlower : ∀ j i : Fin m, j.1 < i.1 → A j i = 0)
    (hdiag : ∀ j : Fin m, A j j ≠ 0) :
    A * fwdInv A = 1 := by
  ext j k
  have h := congrFun (mulVec_fwdSolve A (Pi.single k 1) hlower hdiag) j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, fwdInv, Matrix.one_apply,
    Pi.single_apply, eq_comm] using h

lemma fwdInv_nonneg (A : Matrix (Fin m) (Fin m) ℝ)
    (hdiag : ∀ j : Fin m, 0 < A j j)
    (hoff : ∀ j i : Fin m, i.1 < j.1 → A j i ≤ 0) :
    ∀ j k : Fin m, 0 ≤ fwdInv A j k := by
  intro j k
  refine fwdSolve_nonneg A (Pi.single k 1) hdiag hoff ?_ j
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

end ForwardSubstitution

/-! ## Lemma 3 (`lem:m-matrix`): Row-Rescaled M-Matrix Perturbation -/

/-- **Lemma 3 (`lem:m-matrix`)**: Row-rescaled M-matrix perturbation bound.
Let `M = L + U` where `L` is lower triangular with `L_{j,j} < 0` and `L_{j,i} ≥ 0` for `i < j`,
and `U` is strictly upper triangular. Let `x₀ = (-L)⁻¹ 1 > 0` and
`η = ∑_j (∑_{i > j} |U_{j,i}| x₀_i) / (|L_{j,j}| x₀_j)`.
If `η < 1/2`, then `M` is invertible (`IsUnit M.det`) and its unique solution `x` to `M x = -1`
satisfies `((1 - 2η) / (1 - η)) * x₀ j ≤ x j ≤ (1 / (1 - η)) * x₀ j` for all `j`. -/
theorem m_matrix_perturbation {m : ℕ}
    (L U : Matrix (Fin m) (Fin m) ℝ)
    (hL_lower : ∀ j i : Fin m, j.1 < i.1 → L j i = 0)
    (hL_diag : ∀ j : Fin m, L j j < 0)
    (hL_off : ∀ j i : Fin m, i.1 < j.1 → 0 ≤ L j i)
    (hU_upper : ∀ j i : Fin m, i.1 ≤ j.1 → U j i = 0) :
    let x₀ : Fin m → ℝ := fwdSolve (-L) (fun _ => 1)
    let η : ℝ := ∑ j : Fin m,
      (∑ i : Fin m, if j.1 < i.1 then |U j i| * x₀ i else 0) / (|L j j| * x₀ j)
    (∀ j : Fin m, 0 < x₀ j) ∧
    ((-L).mulVec x₀ = fun _ => 1) ∧
    (η < 1 / 2 →
      IsUnit (L + U).det ∧
      ∃ x : Fin m → ℝ,
        (L + U).mulVec x = (fun _ => -1) ∧
        ∀ j : Fin m,
          (1 - 2 * η) / (1 - η) * x₀ j ≤ x j ∧ x j ≤ 1 / (1 - η) * x₀ j) := by
  intro x₀ η
  have hA_lower : ∀ j i : Fin m, j.1 < i.1 → (-L) j i = 0 := fun j i h => by
    simp [hL_lower j i h]
  have hA_diag : ∀ j : Fin m, 0 < (-L) j j := fun j => by
    simp [neg_pos.mpr (hL_diag j)]
  have hA_diag_ne : ∀ j : Fin m, (-L) j j ≠ 0 := fun j => (hA_diag j).ne'
  have hA_off : ∀ j i : Fin m, i.1 < j.1 → (-L) j i ≤ 0 := fun j i h => by
    simp [neg_nonpos.mpr (hL_off j i h)]
  have hx₀_pos : ∀ j : Fin m, 0 < x₀ j :=
    fwdSolve_pos (-L) (fun _ => 1) hA_diag hA_off (fun _ => zero_lt_one)
  have hx₀_eq : (-L).mulVec x₀ = fun _ => 1 :=
    mulVec_fwdSolve (-L) (fun _ => 1) hA_lower hA_diag_ne
  refine ⟨hx₀_pos, hx₀_eq, fun hη => ?_⟩
  have hη_nonneg : 0 ≤ η := by
    refine Finset.sum_nonneg fun j _ => div_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (hx₀_pos i).le
      · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (hx₀_pos j).le
  have hη_lt_one : η < 1 := by linarith
  -- Define P, w, ρ, δ
  let P : Fin m → ℝ := fun j => ∑ i : Fin m, if j.1 < i.1 then |U j i| * x₀ i else 0
  let w : Fin m → ℝ := fwdSolve (-L) P
  let ρ : Fin m → ℝ := fun j => w j / x₀ j
  let δ : Fin m → ℝ := fun j => P j / (|L j j| * x₀ j)
  have hP_nonneg : ∀ j : Fin m, 0 ≤ P j := fun j =>
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (hx₀_pos i).le
      · exact le_rfl
  have hδ_nonneg : ∀ j : Fin m, 0 ≤ δ j := fun j =>
    div_nonneg (hP_nonneg j) (mul_nonneg (abs_nonneg _) (hx₀_pos j).le)
  have hρ_le_sum : ∀ j : Fin m, ρ j ≤ ∑ h : Fin m, if h.1 ≤ j.1 then δ h else 0 := by
    intro j
    induction hj : j.1 using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      have habs : |L j j| = -L j j := abs_of_neg (hL_diag j)
      have hden_pos : 0 < (-L j j) * x₀ j := mul_pos (by linarith [hL_diag j]) (hx₀_pos j)
      -- From (-L) *ᵥ w = P and (-L) *ᵥ x₀ = 1
      have hw_eq : (-L j j) * w j = P j + ∑ h : Fin m, if h.1 < j.1 then L j h * w h else 0 := by
        have h1 := fwdSolve_eq (-L) P j
        have hne : (-L) j j ≠ 0 := hA_diag_ne j
        have h2 : (-L) j j * w j =
            P j - ∑ i : Fin m, if i.1 < j.1 then (-L) j i * w i else 0 := by
          change (-L) j j * fwdSolve (-L) P j = _
          rw [h1, mul_div_cancel₀ _ hne]
        simp only [Matrix.neg_apply, neg_mul] at h2
        have h3 : (∑ i : Fin m, if i.1 < j.1 then -(L j i * w i) else 0) =
            -(∑ i : Fin m, if i.1 < j.1 then L j i * w i else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        linarith
      have hx_eq : (-L j j) * x₀ j = 1 + ∑ h : Fin m, if h.1 < j.1 then L j h * x₀ h else 0 := by
        have h1 := fwdSolve_eq (-L) (fun _ => 1) j
        have hne : (-L) j j ≠ 0 := hA_diag_ne j
        have h2 : (-L) j j * x₀ j =
            1 - ∑ i : Fin m, if i.1 < j.1 then (-L) j i * x₀ i else 0 := by
          change (-L) j j * fwdSolve (-L) (fun _ => 1) j = _
          rw [h1, mul_div_cancel₀ _ hne]
        simp only [Matrix.neg_apply, neg_mul] at h2
        have h3 : (∑ i : Fin m, if i.1 < j.1 then -(L j i * x₀ i) else 0) =
            -(∑ i : Fin m, if i.1 < j.1 then L j i * x₀ i else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        linarith
      let S_prev : ℝ := ∑ h : Fin m, if h.1 < j.1 then δ h else 0
      have hS_prev_nn : 0 ≤ S_prev := Finset.sum_nonneg fun h _ => by
        split_ifs
        · exact hδ_nonneg h
        · exact le_rfl
      have hsum_bound :
          (∑ h : Fin m, if h.1 < j.1 then L j h * w h else 0) ≤
            (∑ h : Fin m, if h.1 < j.1 then L j h * x₀ h else 0) * S_prev := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun h _ => ?_
        by_cases hlt : h.1 < j.1
        · simp only [hlt, ↓reduceIte]
          have hρh : ρ h ≤ S_prev := by
            have h1 := ih h.1 (hj ▸ hlt) h rfl
            refine h1.trans (Finset.sum_le_sum fun r _ => ?_)
            split_ifs with hr1 hr2
            · exact le_rfl
            · omega
            · exact hδ_nonneg r
            · exact le_rfl
          have hwh : w h = x₀ h * ρ h := by
            dsimp only [ρ]; field_simp [(hx₀_pos h).ne']
          rw [hwh, mul_assoc]
          have hcoeff : 0 ≤ L j h * x₀ h := mul_nonneg (hL_off j h hlt) (hx₀_pos h).le
          calc L j h * (x₀ h * ρ h) = (L j h * x₀ h) * ρ h := by ring
            _ ≤ (L j h * x₀ h) * S_prev := mul_le_mul_of_nonneg_left hρh hcoeff
            _ = L j h * (x₀ h * S_prev) := by ring
        · simp [hlt]
      have hmain : (-L j j) * x₀ j * ρ j ≤ P j + (-L j j) * x₀ j * S_prev := by
        have h1 : (-L j j) * x₀ j * ρ j = (-L j j) * w j := by
          dsimp only [ρ]; field_simp [(hx₀_pos j).ne']
        rw [h1, hw_eq]
        have h2 : (∑ h : Fin m, if h.1 < j.1 then L j h * x₀ h else 0) ≤ (-L j j) * x₀ j := by
          linarith
        nlinarith [hsum_bound, hS_prev_nn]
      have hdiv : ρ j ≤ P j / ((-L j j) * x₀ j) + S_prev := by
        have h3 : ρ j * ((-L j j) * x₀ j) ≤ (P j / ((-L j j) * x₀ j) + S_prev) * ((-L j j) * x₀ j) := by
          rw [add_mul, div_mul_cancel₀ _ hden_pos.ne']
          linarith [hmain]
        exact le_of_mul_le_mul_right h3 hden_pos
      have hsplit_sum : (∑ h : Fin m, if h.1 ≤ j.1 then δ h else 0) = δ j + S_prev := by
        dsimp only [S_prev]
        have hsingle : δ j = ∑ h : Fin m, if j = h then δ h else 0 := by simp
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hjeq : j = h
        · subst hjeq; simp
        · have hne : h.1 ≠ j.1 := fun h' => hjeq (Fin.ext h'.symm)
          by_cases hlt : h.1 < j.1
          · simp [hjeq, hlt, hlt.le]
          · have hnotle : ¬ h.1 ≤ j.1 := by omega
            simp [hjeq, hlt, hnotle]
      rw [← hj, hsplit_sum]
      simpa only [δ, habs] using hdiv
  have hρ_le_η : ∀ j : Fin m, ρ j ≤ η := fun j =>
    (hρ_le_sum j).trans (Finset.sum_le_sum fun h _ => by
      split_ifs
      · exact le_rfl
      · exact hδ_nonneg h)
  -- Define Linv = fwdInv (-L) and K = D⁻¹ * Linv * U * D
  let Linv : Matrix (Fin m) (Fin m) ℝ := fwdInv (-L)
  have hLinv_mul : (-L) * Linv = 1 := mul_fwdInv (-L) hA_lower hA_diag_ne
  have hLinv_nn : ∀ j h : Fin m, 0 ≤ Linv j h := fwdInv_nonneg (-L) hA_diag hA_off
  let K : Matrix (Fin m) (Fin m) ℝ := fun j i => (x₀ j)⁻¹ * ((Linv * U) j i) * x₀ i
  -- Row sum of |K| is at most η
  have hK_row : ∀ j : Fin m, ∑ i : Fin m, |K j i| ≤ η := by
    intro j
    have h1 : ∀ i : Fin m, |K j i| ≤ (x₀ j)⁻¹ * (∑ h : Fin m, Linv j h * |U h i|) * x₀ i := by
      intro i
      dsimp only [K]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hx₀_pos j)), abs_of_pos (hx₀_pos i)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (hx₀_pos j)).le)
        (hx₀_pos i).le
      simp only [Matrix.mul_apply]
      calc |∑ h : Fin m, Linv j h * U h i|
          ≤ ∑ h : Fin m, |Linv j h * U h i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ h : Fin m, Linv j h * |U h i| := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [abs_mul, abs_of_nonneg (hLinv_nn j h)]
    have h2 : ∑ i : Fin m, (x₀ j)⁻¹ * (∑ h : Fin m, Linv j h * |U h i|) * x₀ i = ρ j := by
      have hcomm : ∑ i : Fin m, (∑ h : Fin m, Linv j h * |U h i|) * x₀ i =
          ∑ h : Fin m, Linv j h * P h := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only [P]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hlt
        · ring
        · have hle : i.1 ≤ h.1 := not_lt.mp hlt
          rw [hU_upper h i hle, abs_zero, mul_zero, zero_mul]
      calc ∑ i : Fin m, (x₀ j)⁻¹ * (∑ h : Fin m, Linv j h * |U h i|) * x₀ i
          = (x₀ j)⁻¹ * ∑ i : Fin m, (∑ h : Fin m, Linv j h * |U h i|) * x₀ i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (x₀ j)⁻¹ * ∑ h : Fin m, Linv j h * P h := by rw [hcomm]
        _ = (x₀ j)⁻¹ * (Linv.mulVec P j) := rfl
        _ = (x₀ j)⁻¹ * w j := by rw [fwdInv_mulVec]
        _ = ρ j := by dsimp only [ρ]; ring
    calc ∑ i : Fin m, |K j i|
        ≤ ∑ i : Fin m, (x₀ j)⁻¹ * (∑ h : Fin m, Linv j h * |U h i|) * x₀ i :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ρ j := h2
      _ ≤ η := hρ_le_η j
  -- Prove 1 - K is injective on Fin m → ℝ, hence bijective / invertible
  have hIK_inj : Function.Injective ((1 - K).mulVecLin) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_cases hm : m = 0
    · subst hm; exact Subsingleton.elim v 0
    · haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let S : Finset ℝ := Finset.univ.image (fun j : Fin m => |v j|)
      have hS_ne : S.Nonempty := Finset.univ_nonempty.image _
      let Mv : ℝ := S.max' hS_ne
      have hMv_ge : ∀ j : Fin m, |v j| ≤ Mv := fun j =>
        Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hMv_nn : 0 ≤ Mv := le_trans (abs_nonneg _) (hMv_ge (Classical.arbitrary (Fin m)))
      have hv_eq : ∀ j : Fin m, v j = (K.mulVec v) j := by
        intro j
        have hj := congrFun hv j
        simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.zero_apply, sub_eq_zero] at hj
        exact hj
      have hMv_le : Mv ≤ η * Mv := by
        refine Finset.max'_le S hS_ne _ ?_
        intro y hy
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        rw [hv_eq j]
        calc |(K.mulVec v) j|
            = |∑ i : Fin m, K j i * v i| := rfl
          _ ≤ ∑ i : Fin m, |K j i * v i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, |K j i| * |v i| := by
              refine Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin m, |K j i| * Mv :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMv_ge i) (abs_nonneg _)
          _ = (∑ i : Fin m, |K j i|) * Mv := (Finset.sum_mul _ _ _).symm
          _ ≤ η * Mv := mul_le_mul_of_nonneg_right (hK_row j) hMv_nn
      have hMv_zero : Mv = 0 := by nlinarith
      ext j
      have : |v j| ≤ 0 := hMv_zero ▸ hMv_ge j
      exact abs_nonpos_iff.mp this
  have hIK_surj : Function.Surjective ((1 - K).mulVecLin) :=
    LinearMap.injective_iff_surjective.mp hIK_inj
  -- Obtain z with (1 - K) *ᵥ z = 1
  obtain ⟨z, hz⟩ := hIK_surj (fun _ => 1)
  have hz_eq : (1 - K).mulVec z = fun _ => 1 := hz
  -- Bound |z j - 1| ≤ η / (1 - η)
  have hz_bound : ∀ j : Fin m, |z j - 1| ≤ η / (1 - η) := by
    by_cases hm : m = 0
    · subst hm; intro j; exact j.elim0
    · haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let S : Finset ℝ := Finset.univ.image (fun j : Fin m => |z j - 1|)
      have hS_ne : S.Nonempty := Finset.univ_nonempty.image _
      let Mz : ℝ := S.max' hS_ne
      have hMz_ge : ∀ j : Fin m, |z j - 1| ≤ Mz := fun j =>
        Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hMz_le : Mz ≤ η * (1 + Mz) := by
        refine Finset.max'_le S hS_ne _ ?_
        intro y hy
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        have hj : z j - 1 = (K.mulVec z) j := by
          have h := congrFun hz_eq j
          simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h
          linarith
        rw [hj]
        calc |(K.mulVec z) j|
            = |∑ i : Fin m, K j i * z i| := rfl
          _ ≤ ∑ i : Fin m, |K j i * z i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, |K j i| * |z i| :=
              Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin m, |K j i| * (1 + Mz) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have htri : |z i| ≤ 1 + |z i - 1| := by
                have := abs_add_le (1 : ℝ) (z i - 1)
                simp only [add_sub_cancel, abs_one] at this
                exact this
              linarith [hMz_ge i]
          _ = (∑ i : Fin m, |K j i|) * (1 + Mz) := (Finset.sum_mul _ _ _).symm
          _ ≤ η * (1 + Mz) := mul_le_mul_of_nonneg_right (hK_row j) (by
              have : 0 ≤ Mz := le_trans (abs_nonneg _) (hMz_ge (Classical.arbitrary (Fin m)))
              linarith)
      have hMz_bound : Mz ≤ η / (1 - η) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 - η)]
        linarith
      intro j
      exact (hMz_ge j).trans hMz_bound
  -- Define x j = x₀ j * z j and verify (L + U) *ᵥ x = -1
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal x₀
  let Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j => (x₀ j)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    simp [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [(hx₀_pos i).ne']
    · simp [h]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    simp [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [(hx₀_pos i).ne']
    · simp [h]
  have hK_eq : K = Dinv * Linv * U * D := by
    ext j i
    simp only [K, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_assoc]
  have hfact : -(L + U) = (-L) * D * (1 - K) * Dinv := by
    symm
    calc (-L) * D * (1 - K) * Dinv
        = (-L) * D * Dinv - (-L) * D * K * Dinv := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
      _ = (-L) * (D * Dinv) - (-L) * (D * Dinv) * Linv * U * (D * Dinv) := by
          rw [hK_eq]; simp [Matrix.mul_assoc]
      _ = (-L) - ((-L) * Linv) * U := by
          rw [hDDinv, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = (-L) - U := by rw [hLinv_mul, Matrix.one_mul]
      _ = -(L + U) := by ext i j; simp; ring
  -- Show IsUnit (L + U).det
  have hdet_unit : IsUnit (L + U).det := by
    have h1 : IsUnit (-L).det := by
      have hmul : (-L).det * Linv.det = 1 := by
        rw [← Matrix.det_mul, hLinv_mul, Matrix.det_one]
      exact IsUnit.of_mul_eq_one _ hmul
    have h2 : IsUnit D.det := by
      have hmul : D.det * Dinv.det = 1 := by
        rw [← Matrix.det_mul, hDDinv, Matrix.det_one]
      exact IsUnit.of_mul_eq_one _ hmul
    have h3 : IsUnit Dinv.det := by
      have hmul : Dinv.det * D.det = 1 := by
        rw [← Matrix.det_mul, hDinvD, Matrix.det_one]
      exact IsUnit.of_mul_eq_one _ hmul
    have h4 : IsUnit (1 - K).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      have hbij : Function.Bijective ((1 - K).mulVecLin) := ⟨hIK_inj, hIK_surj⟩
      let e := LinearEquiv.ofBijective _ hbij
      let B : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
      have hmul : (1 - K) * B = 1 := by
        apply Matrix.ext_of_mulVec_single
        intro j
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        change (1 - K).mulVecLin (B.mulVecLin (Pi.single j 1)) = Pi.single j 1
        have hB : B.mulVecLin = e.symm.toLinearMap := by
          dsimp only [B]; exact Matrix.toLin'_toMatrix' _
        rw [hB]
        exact e.apply_symm_apply (Pi.single j 1)
      have hmul' : B * (1 - K) = 1 := by
        apply Matrix.ext_of_mulVec_single
        intro j
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        change B.mulVecLin ((1 - K).mulVecLin (Pi.single j 1)) = Pi.single j 1
        have hB : B.mulVecLin = e.symm.toLinearMap := by
          dsimp only [B]; exact Matrix.toLin'_toMatrix' _
        rw [hB]
        exact e.symm_apply_apply (Pi.single j 1)
      exact ⟨⟨1 - K, B, hmul, hmul'⟩, rfl⟩
    have hneg : IsUnit (-(L + U)).det := by
      rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      exact ((h1.mul h2).mul h4).mul h3
    rw [Matrix.det_neg, Fintype.card_fin] at hneg
    have hpow : IsUnit ((-1 : ℝ) ^ m) := (isUnit_neg_one (α := ℝ)).pow m
    exact (hpow.mul_left_iff).mp hneg
  refine ⟨hdet_unit, fun j => x₀ j * z j, ?_, ?_⟩
  · have hx_vec : (fun j => x₀ j * z j) = D.mulVec z := by
      ext j; simp [D, Matrix.mulVec_diagonal]
    have hneg_eq : (-(L + U)).mulVec (D.mulVec z) = fun _ => 1 := by
      rw [hfact]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((-L) * D * (1 - K)) Dinv D, hDinvD, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec, hz_eq]
      rw [← Matrix.mulVec_mulVec]
      have h2 : D.mulVec (fun _ => 1) = x₀ := by
        ext j; simp [D, Matrix.mulVec_diagonal]
      rw [h2, hx₀_eq]
    rw [hx_vec]
    ext j
    have hj := congrFun hneg_eq j
    simp only [Matrix.neg_mulVec, Pi.neg_apply] at hj
    linarith
  · intro j
    have hzj := hz_bound j
    rw [abs_le] at hzj
    have h1 : (1 - 2 * η) / (1 - η) ≤ z j := by
      have : 1 - η / (1 - η) = (1 - 2 * η) / (1 - η) := by
        field_simp [(by linarith : 1 - η ≠ 0)]; ring
      linarith
    have h2 : z j ≤ 1 / (1 - η) := by
      have : 1 + η / (1 - η) = 1 / (1 - η) := by
        field_simp [(by linarith : 1 - η ≠ 0)]; ring
      linarith
    exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_right h1 (hx₀_pos j).le,
           by simpa [mul_comm] using mul_le_mul_of_nonneg_right h2 (hx₀_pos j).le⟩

/-- Transpose version of Lemma 3 (`lem:m-matrix`): reversing the index order via `Fin.rev`
reduces `Mᵀ = Lᵀ + Uᵀ` to the lower-triangular perturbation theorem. -/
theorem m_matrix_perturbation_transpose {m : ℕ}
    (L U : Matrix (Fin m) (Fin m) ℝ)
    (hL_lower : ∀ j i : Fin m, j.1 < i.1 → L j i = 0)
    (hL_diag : ∀ j : Fin m, L j j < 0)
    (hL_off : ∀ j i : Fin m, i.1 < j.1 → 0 ≤ L j i)
    (hU_upper : ∀ j i : Fin m, i.1 ≤ j.1 → U j i = 0) :
    let L' : Matrix (Fin m) (Fin m) ℝ := fun j i => L i.rev j.rev
    let U' : Matrix (Fin m) (Fin m) ℝ := fun j i => U i.rev j.rev
    let a₀ : Fin m → ℝ := fun i => fwdSolve (-L') (fun _ => 1) i.rev
    let η : ℝ := ∑ i : Fin m,
      (∑ j : Fin m, if j.1 < i.1 then |U j i| * a₀ j else 0) / (|L i i| * a₀ i)
    (∀ i : Fin m, 0 < a₀ i) ∧
    ((-Lᵀ).mulVec a₀ = fun _ => 1) ∧
    (η < 1 / 2 →
      IsUnit (L + U)ᵀ.det ∧
      ∃ a : Fin m → ℝ,
        (L + U)ᵀ.mulVec a = (fun _ => -1) ∧
        ∀ i : Fin m,
          (1 - 2 * η) / (1 - η) * a₀ i ≤ a i ∧ a i ≤ 1 / (1 - η) * a₀ i) := by
  intro L' U' a₀ η
  have hrev_lt : ∀ a b : Fin m, a.1 < b.1 ↔ b.rev.1 < a.rev.1 := by
    intro a b; simp [Fin.rev]; omega
  have hrev_le : ∀ a b : Fin m, a.1 ≤ b.1 ↔ b.rev.1 ≤ a.rev.1 := by
    intro a b; simp [Fin.rev]; omega
  have hL'_lower : ∀ j i : Fin m, j.1 < i.1 → L' j i = 0 := fun j i h =>
    hL_lower i.rev j.rev ((hrev_lt j i).mp h)
  have hL'_diag : ∀ j : Fin m, L' j j < 0 := fun j => hL_diag j.rev
  have hL'_off : ∀ j i : Fin m, i.1 < j.1 → 0 ≤ L' j i := fun j i h =>
    hL_off i.rev j.rev ((hrev_lt i j).mp h)
  have hU'_upper : ∀ j i : Fin m, i.1 ≤ j.1 → U' j i = 0 := fun j i h =>
    hU_upper i.rev j.rev ((hrev_le i j).mp h)
  have hmain := m_matrix_perturbation L' U' hL'_lower hL'_diag hL'_off hU'_upper
  rcases hmain with ⟨hx₀_pos, hx₀_eq, hpert⟩
  have hη_eq : η = ∑ j : Fin m,
      (∑ i : Fin m, if j.1 < i.1 then |U' j i| * fwdSolve (-L') (fun _ => 1) i else 0) /
        (|L' j j| * fwdSolve (-L') (fun _ => 1) j) := by
    dsimp only [η, a₀, L', U']
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev]
      by_cases h : i.rev.1 < j.rev.1
      · have h' : j.1 < i.1 := (hrev_lt j i).mpr h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ j.1 < i.1 := fun hc => h ((hrev_lt j i).mp hc)
        simp only [h, h', ↓reduceIte]
    · simp [Fin.revPerm_apply, Fin.rev_rev]
  refine ⟨fun i => hx₀_pos i.rev, ?_, fun hη => ?_⟩
  · ext i
    have h := congrFun hx₀_eq i.rev
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply] at h ⊢
    rw [← Equiv.sum_comp Fin.revPerm]
    simpa [L', a₀, Fin.revPerm_apply] using h
  · rw [hη_eq] at hη
    obtain ⟨hdet', x', hx'_eq, hx'_bd⟩ := hpert hη
    have hdetT : IsUnit (L + U)ᵀ.det := by
      have hconj : (L' + U') = (L + U)ᵀ.submatrix Fin.revPerm Fin.revPerm := by
        ext j i; rfl
      rw [hconj, Matrix.det_submatrix_equiv_self Fin.revPerm] at hdet'
      exact hdet'
    refine ⟨hdetT, fun i => x' i.rev, ?_, fun i => ?_⟩
    · ext i
      have h := congrFun hx'_eq i.rev
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply] at h ⊢
      rw [← Equiv.sum_comp Fin.revPerm]
      simpa [L', U', Fin.revPerm_apply] using h
    · rw [hη_eq]
      exact hx'_bd i.rev

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct
