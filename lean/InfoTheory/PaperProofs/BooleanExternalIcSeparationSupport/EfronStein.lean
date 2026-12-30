import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.TensorOp

/-! Efron--Stein components for an arbitrary finite product law, defined by products of
the coordinate operators `E_i` and `D_i = I - E_i`. For the uniform law the
components agree with the kernel form used in the proofs. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

section General

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω]

/-- Expectation of `F(U)` for `U ~ ν^n`. -/
def prodMean (ν : ProbDist Ω) (F : (n → Ω) → ℝ) : ℝ := ∑ u, (∏ i, ν.pmf (u i)) * F u

/-- The coordinate averaging operator `E_i`. -/
def coordAvg (ν : ProbDist Ω) (i : n) (F : (n → Ω) → ℝ) : (n → Ω) → ℝ :=
  fun u => ∑ a, ν.pmf a * F (Function.update u i a)

/-- The zero-mean difference operator `D_i = I - E_i`. -/
def coordDiff (ν : ProbDist Ω) (i : n) (F : (n → Ω) → ℝ) : (n → Ω) → ℝ :=
  fun u => F u - coordAvg ν i F u

/-- The factor contributed by coordinate `i` to the component on `S`. -/
def coordOp (ν : ProbDist Ω) (S : Finset n) (i : n) (F : (n → Ω) → ℝ) : (n → Ω) → ℝ :=
  if i ∈ S then coordDiff ν i F else coordAvg ν i F

/-- The Efron--Stein component `F_S = (∏_{i ∈ S} D_i ∏_{j ∉ S} E_j) F`. -/
def efronStein (ν : ProbDist Ω) (S : Finset n) (F : (n → Ω) → ℝ) : (n → Ω) → ℝ :=
  (Finset.univ : Finset n).toList.foldr (coordOp ν S) F

/-- The degree-`d` homogeneous part `F^{=d}`. -/
def levelPart (ν : ProbDist Ω) (d : ℕ) (F : (n → Ω) → ℝ) : (n → Ω) → ℝ :=
  fun u => ∑ S ∈ Finset.powersetCard d Finset.univ, efronStein ν S F u

/-- The mean of `F` after the coordinates in `T` have been fixed to the values of `t`. -/
def restrictedMean (ν : ProbDist Ω) (T : Finset n) (t : n → Ω) (F : (n → Ω) → ℝ) : ℝ :=
  prodMean ν (fun u => F (fun i => if i ∈ T then t i else u i))

end General

section Uniform

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

theorem prodMean_uniform (F : (n → Ω) → ℝ) : prodMean ProbDist.uniform F = mean F := by
  simp only [prodMean, mean, ProbDist.uniform, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow, ← Finset.mul_sum]
  rw [one_div, inv_pow, div_eq_inv_mul]

theorem coordAvg_uniform (i : n) (F : (n → Ω) → ℝ) :
    coordAvg ProbDist.uniform i F =
      tensorOp (fun j => if j = i then avgKernel else idKernel) F := by
  funext u
  have hM : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprod (w : n → Ω) :
      (∏ j, (if j = i then avgKernel else idKernel) (u j) (w j)) =
        if Function.update u i (w i) = w then (Fintype.card Ω : ℝ) ^ (Fintype.card n - 1)
          else 0 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, avgKernel, one_mul]
    split_ifs with h
    · rw [← Finset.card_univ (α := n), ← Finset.card_erase_of_mem (Finset.mem_univ i)]
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji := Finset.ne_of_mem_erase hj
      have hj2 : u j = w j := by
        have := congrFun h j
        rwa [Function.update_of_ne hji] at this
      simp [hji, idKernel, hj2]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      have hji : j ≠ i := by
        rintro rfl
        simp at hj
      rw [Function.update_of_ne hji] at hj
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
      simp [hji, idKernel, hj]
  have hsum : (∑ w : n → Ω, (if Function.update u i (w i) = w then
      (Fintype.card Ω : ℝ) ^ (Fintype.card n - 1) else 0) * F w) =
      ∑ a : Ω, (Fintype.card Ω : ℝ) ^ (Fintype.card n - 1) * F (Function.update u i a) := by
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun w => w i) (fun a => Function.update u i a) ?_ ?_ ?_ ?_ ?_
    · intro w _
      exact Finset.mem_univ _
    · intro a _
      simp
    · intro w hw
      exact (Finset.mem_filter.mp hw).2
    · intro a _
      simp
    · intro w hw
      rw [(Finset.mem_filter.mp hw).2]
  have hcard : (Fintype.card (n → Ω) : ℝ) =
      (Fintype.card Ω : ℝ) ^ (Fintype.card n - 1) * Fintype.card Ω := by
    rw [Fintype.card_fun, Nat.cast_pow, ← pow_succ]
    congr 1
    have : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  simp only [tensorOp, mean, hprod, hsum, hcard, coordAvg, ProbDist.uniform, ← Finset.mul_sum]
  field_simp

theorem coordOp_uniform (S : Finset n) (i : n) (F : (n → Ω) → ℝ) :
    coordOp ProbDist.uniform S i F =
      tensorOp (fun j => if j = i then esKernel S i else idKernel) F := by
  unfold coordOp esKernel
  split_ifs with h
  · funext u
    have h1 := congrFun (tensorOp_id F) u
    unfold coordDiff
    rw [coordAvg_uniform, ← h1]
    simp only [tensorOp, ← mean_sub]
    congr 1
    funext w
    rw [← sub_mul]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => (if j = i then avgKernel else idKernel) (u j) (w j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => (if j = i then diffKernel else idKernel) (u j) (w j)) (Finset.mem_univ i)]
    have he (k : Ω → Ω → ℝ) : (∏ j ∈ Finset.univ.erase i,
        (if j = i then k else idKernel) (u j) (w j)) =
        ∏ j ∈ Finset.univ.erase i, idKernel (u j) (w j) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [he, he]
    simp only [↓reduceIte, diffKernel, avgKernel]
    ring
  · exact coordAvg_uniform i F

/-- Any application order of the coordinate operators gives the kernel form. -/
theorem foldr_coordOp_uniform (S : Finset n) (F : (n → Ω) → ℝ) (l : List n) (hl : l.Nodup) :
    l.foldr (coordOp ProbDist.uniform S) F =
      tensorOp (fun j => if j ∈ l then esKernel S j else idKernel) F := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte]
    exact (tensorOp_id F).symm
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hl).1
    rw [List.foldr_cons, ih (List.nodup_cons.mp hl).2, coordOp_uniform, tensorOp_comp]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte, hi, List.mem_cons, true_or, kComp_id_right]
    · by_cases hjl : j ∈ l <;> simp [hj, hjl, kComp_id_left]

/-- For the uniform law the operator definition agrees with the kernel form. -/
theorem efronStein_uniform (S : Finset n) (F : (n → Ω) → ℝ) :
    efronStein ProbDist.uniform S F = esComp S F := by
  unfold efronStein esComp
  rw [foldr_coordOp_uniform S F _ (Finset.nodup_toList _)]
  simp

theorem levelPart_uniform (d : ℕ) (F : (n → Ω) → ℝ) :
    levelPart ProbDist.uniform d F =
      fun u => ∑ S ∈ Finset.powersetCard d Finset.univ, esComp S F u := by
  funext u
  simp only [levelPart, efronStein_uniform]

theorem prodMean_levelPart_uniform (d : ℕ) (F : (n → Ω) → ℝ) :
    prodMean ProbDist.uniform (fun u => levelPart ProbDist.uniform d F u ^ 2) =
      ∑ S ∈ Finset.powersetCard d Finset.univ, normSq (esComp S F) := by
  rw [← normSq_sum_esComp, prodMean_uniform, levelPart_uniform]
  simp only [normSq, l2Inner, pow_two]

end Uniform

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
