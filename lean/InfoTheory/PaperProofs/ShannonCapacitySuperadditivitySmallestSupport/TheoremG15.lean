import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.BasicTools
import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.GraphTK33

/-!
# Theorem 1: Closed-Form 15-Vertex Construction `G₁₅ = T(K_{3,3})ᶜ`

Certifies:
* `lovaszTheta_T_K33_eq`: `ϑ(G₁₅ᶜ) = 12 - 6√2`
* `lovaszTheta_G15_eq`: `ϑ(G₁₅) = (5 + √13) / 2`
* `theorem_G15`: full Theorem 1 (`thm:G15`) including strict supermultiplicativity
  and strict superadditivity (`s* ≤ 30`, `n₀ ≤ 15`).
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonUnionProductAntiflag
open WitsenhausenForestSubadditivity (haemersMinrank)

/-! ## Exact integer quadratic-ring arithmetic `ℤ[√d]` -/

structure QuadZ (d : ℕ) where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace QuadZ

def zero (d : ℕ) : QuadZ d := ⟨0, 0⟩
def add {d : ℕ} (x y : QuadZ d) : QuadZ d := ⟨x.a + y.a, x.b + y.b⟩
def sub {d : ℕ} (x y : QuadZ d) : QuadZ d := ⟨x.a - y.a, x.b - y.b⟩
def mul {d : ℕ} (x y : QuadZ d) : QuadZ d :=
  ⟨x.a * y.a + (d : ℤ) * x.b * y.b, x.a * y.b + x.b * y.a⟩
def smul {d : ℕ} (c : ℤ) (x : QuadZ d) : QuadZ d := ⟨c * x.a, c * x.b⟩

noncomputable def eval {d : ℕ} (x : QuadZ d) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt d

theorem eval_zero (d : ℕ) : (zero d).eval = 0 := by simp [zero, eval]

theorem eval_add {d : ℕ} (x y : QuadZ d) : (add x y).eval = x.eval + y.eval := by
  simp only [add, eval, Int.cast_add]; ring

theorem eval_sub {d : ℕ} (x y : QuadZ d) : (sub x y).eval = x.eval - y.eval := by
  simp only [sub, eval, Int.cast_sub]; ring

theorem eval_smul {d : ℕ} (c : ℤ) (x : QuadZ d) : (smul c x).eval = (c : ℝ) * x.eval := by
  simp only [smul, eval, Int.cast_mul]; ring

theorem eval_mul {d : ℕ} (x y : QuadZ d) : (mul x y).eval = x.eval * y.eval := by
  simp only [mul, eval, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * hsq

def sumFin {d n : ℕ} (f : Fin n → QuadZ d) : QuadZ d :=
  (List.finRange n).foldl (fun acc k => add acc (f k)) (zero d)

theorem eval_foldl_add {d : ℕ} {α : Type*} (l : List α) (f : α → QuadZ d) (init : QuadZ d) :
    (l.foldl (fun acc k => add acc (f k)) init).eval =
      init.eval + (l.map (fun k => (f k).eval)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, eval_add]
    ring

theorem eval_sumFin {d n : ℕ} (f : Fin n → QuadZ d) :
    (sumFin f).eval = ∑ k : Fin n, (f k).eval := by
  unfold sumFin
  rw [eval_foldl_add, eval_zero, zero_add]
  simpa [Finset.sum_toList] using (Fin.sum_univ_def (fun k : Fin n => (f k).eval)).symm

end QuadZ

/-! ## Dual and primal certificates for `ϑ(T(K_{3,3})) = 12 - 6√2` -/

private def Y15_z (i j : Fin 15) : QuadZ 2 :=
  if i == j then ⟨1, 0⟩
  else if adjTK33 i j then
    if i.val < 6 && j.val < 6 then ⟨-3, 2⟩
    else if 6 ≤ i.val && 6 ≤ j.val then ⟨-5, 3⟩
    else ⟨7, -6⟩
  else ⟨1, 0⟩

private def D15_z (i j : Fin 15) : QuadZ 2 :=
  QuadZ.sub (if i == j then ⟨12, -6⟩ else QuadZ.zero 2) (Y15_z i j)

private def wD15 : Fin 5 → QuadZ 2 :=
  ![⟨44, (-24 : ℤ)⟩, ⟨132, (-75 : ℤ)⟩, ⟨2744, (-1715 : ℤ)⟩, ⟨4802, (-2401 : ℤ)⟩, ⟨14406, (-7203 : ℤ)⟩]

private def vD15 : Fin 5 → Fin 15 → QuadZ 2 :=
![  ![⟨49, 0⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩, ⟨9, (-4 : ℤ)⟩, ⟨9, (-4 : ℤ)⟩, ⟨9, (-4 : ℤ)⟩, ⟨(-5 : ℤ), 24⟩, ⟨(-5 : ℤ), 24⟩, ⟨(-5 : ℤ), 24⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩, ⟨(-11 : ℤ), (-6 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨28, 0⟩, ⟨(-10 : ℤ), (-6 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨(-4 : ℤ), (-1 : ℤ)⟩, ⟨(-4 : ℤ), (-1 : ℤ)⟩, ⟨(-4 : ℤ), (-1 : ℤ)⟩, ⟨(-4 : ℤ), 13⟩, ⟨(-4 : ℤ), 13⟩, ⟨(-4 : ℤ), 13⟩, ⟨(-10 : ℤ), (-6 : ℤ)⟩, ⟨(-10 : ℤ), (-6 : ℤ)⟩, ⟨(-10 : ℤ), (-6 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨(-2 : ℤ), (-1 : ℤ)⟩, ⟨(-2 : ℤ), (-1 : ℤ)⟩, ⟨(-2 : ℤ), (-1 : ℤ)⟩, ⟨(-2 : ℤ), (-1 : ℤ)⟩, ⟨(-2 : ℤ), (-1 : ℤ)⟩, ⟨(-2 : ℤ), (-1 : ℤ)⟩, ⟨(-2 : ℤ), 2⟩, ⟨(-2 : ℤ), 2⟩, ⟨(-2 : ℤ), 2⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨0, 2⟩, ⟨0, (-1 : ℤ)⟩, ⟨0, (-1 : ℤ)⟩, ⟨0, 2⟩, ⟨0, (-1 : ℤ)⟩, ⟨0, (-1 : ℤ)⟩, ⟨0, 2⟩, ⟨0, (-1 : ℤ)⟩, ⟨0, (-1 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1 : ℤ)⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1 : ℤ)⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, (-1 : ℤ)⟩]]

private theorem D15_factor :
    ∀ i j : Fin 15,
      QuadZ.sumFin (fun k : Fin 5 => QuadZ.mul (wD15 k) (QuadZ.mul (vD15 k i) (vD15 k j))) =
        QuadZ.smul 9604 (D15_z i j) := by
  decide

private theorem wD15_nonneg : ∀ k : Fin 5, 0 ≤ (wD15 k).eval := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  intro k
  fin_cases k <;> simp only [wD15, QuadZ.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> push_cast <;> nlinarith

theorem lovaszTheta_T_K33_le : lovaszTheta T_K33 ≤ 12 - 6 * Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have htpos : 0 < 12 - 6 * Real.sqrt 2 := by nlinarith
  refine lovaszTheta_le_of_dual_sum_outer T_K33 (fun i j => (Y15_z i j).eval) (12 - 6 * Real.sqrt 2) htpos
    (fun i => by simp [Y15_z, QuadZ.eval])
    (fun i j hne hna => by
      have hbf : adjTK33 i j = false := by
        cases h : adjTK33 i j
        · rfl
        · exact absurd h hna
      have hne' : (i == j) = false := beq_false_of_ne hne
      simp [Y15_z, hne', hbf, QuadZ.eval])
    (fun k => (wD15 k).eval / (9604 : ℝ))
    (fun k => div_nonneg (wD15_nonneg k) (by norm_num))
    (fun k i => (vD15 k i).eval) ?_
  intro i j
  have h := congrArg QuadZ.eval (D15_factor i j)
  rw [QuadZ.eval_sumFin, QuadZ.eval_smul] at h
  simp only [QuadZ.eval_mul] at h
  have hdiv : ∑ k : Fin 5, (wD15 k).eval / (9604 : ℝ) * ((vD15 k i).eval * (vD15 k j).eval) =
      (D15_z i j).eval := by
    have hsum : (∑ k : Fin 5, (wD15 k).eval / (9604 : ℝ) * ((vD15 k i).eval * (vD15 k j).eval)) =
        (∑ k : Fin 5, (wD15 k).eval * ((vD15 k i).eval * (vD15 k j).eval)) / (9604 : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h]
    push_cast
    field_simp
  rw [hdiv]
  simp only [D15_z, QuadZ.eval_sub]
  by_cases hij : i = j
  · subst j
    simp [QuadZ.eval]; ring
  · have hne' : (i == j) = false := beq_false_of_ne hij
    simp [hij, hne', QuadZ.eval_zero]

/-! `X15_z = 72 * X15` in `ℤ[√2]` -/
private def X15_z (i j : Fin 15) : QuadZ 2 :=
  if i == j then
    if i.val < 6 then ⟨6, 0⟩ else ⟨4, 0⟩
  else if adjTK33 i j then QuadZ.zero 2
  else
    if i.val < 6 && j.val < 6 then ⟨15, -9⟩
    else if 6 ≤ i.val && 6 ≤ j.val then ⟨5, -3⟩
    else ⟨6, -3⟩

private def wX15 : Fin 10 → QuadZ 2 :=
  ![⟨17298, 0⟩, ⟨(-78 : ℤ), 60⟩, ⟨(-2480 : ℤ), 2232⟩, ⟨17298, 0⟩, ⟨(-78 : ℤ), 60⟩, ⟨(-2480 : ℤ), 2232⟩, ⟨2883, (-961 : ℤ)⟩, ⟨8649, (-2883 : ℤ)⟩, ⟨8649, (-2883 : ℤ)⟩, ⟨25947, (-8649 : ℤ)⟩]

private def vX15 : Fin 10 → Fin 15 → QuadZ 2 :=
![  ![⟨2, 0⟩, ⟨5, (-3 : ℤ)⟩, ⟨5, (-3 : ℤ)⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨93, 0⟩, ⟨51, (-18 : ℤ)⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨12, 14⟩, ⟨12, 14⟩, ⟨12, 14⟩, ⟨12, (-17 : ℤ)⟩, ⟨12, (-17 : ℤ)⟩, ⟨12, (-17 : ℤ)⟩, ⟨24, (-3 : ℤ)⟩, ⟨24, (-3 : ℤ)⟩, ⟨24, (-3 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, (-2 : ℤ)⟩, ⟨1, (-2 : ℤ)⟩, ⟨1, (-2 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨5, (-3 : ℤ)⟩, ⟨5, (-3 : ℤ)⟩, ⟨0, 0⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩, ⟨0, 0⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩, ⟨0, 0⟩, ⟨2, (-1 : ℤ)⟩, ⟨2, (-1 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨93, 0⟩, ⟨51, (-18 : ℤ)⟩, ⟨12, 14⟩, ⟨12, (-17 : ℤ)⟩, ⟨24, (-3 : ℤ)⟩, ⟨12, 14⟩, ⟨12, (-17 : ℤ)⟩, ⟨24, (-3 : ℤ)⟩, ⟨12, 14⟩, ⟨12, (-17 : ℤ)⟩, ⟨24, (-3 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, (-2 : ℤ)⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, (-2 : ℤ)⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, (-2 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨0, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨0, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨1, 0⟩]]

private theorem X15_factor :
    ∀ i j : Fin 15,
      QuadZ.sumFin (fun k : Fin 10 => QuadZ.mul (wX15 k) (QuadZ.mul (vX15 k i) (vX15 k j))) =
        QuadZ.smul 11532 (X15_z i j) := by
  decide

private theorem X15_tr : QuadZ.sumFin (fun i : Fin 15 => X15_z i i) = ⟨72, 0⟩ := by decide
private theorem X15_sum :
    QuadZ.sumFin (fun i : Fin 15 => QuadZ.sumFin (fun j : Fin 15 => X15_z i j)) = ⟨864, -432⟩ := by
  decide

private theorem wX15_nonneg : ∀ k : Fin 10, 0 ≤ (wX15 k).eval := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  intro k
  fin_cases k <;> simp only [wX15, QuadZ.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> push_cast <;> nlinarith

theorem lovaszTheta_T_K33_ge : 12 - 6 * Real.sqrt 2 ≤ lovaszTheta T_K33 := by
  let X : Matrix (Fin 15) (Fin 15) ℝ := fun i j => (X15_z i j).eval
  have hpsd : X.PosSemidef := by
    refine posSemidef_of_sum_outer X
      (fun k => (wX15 k).eval / (11532 : ℝ))
      (fun k => div_nonneg (wX15_nonneg k) (by norm_num))
      (fun k i => (vX15 k i).eval) ?_
    intro i j
    have h := congrArg QuadZ.eval (X15_factor i j)
    rw [QuadZ.eval_sumFin, QuadZ.eval_smul] at h
    simp only [QuadZ.eval_mul] at h
    have hsum : (∑ k : Fin 10, (wX15 k).eval / (11532 : ℝ) * ((vX15 k i).eval * (vX15 k j).eval)) =
        (∑ k : Fin 10, (wX15 k).eval * ((vX15 k i).eval * (vX15 k j).eval)) / (11532 : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h]
    push_cast
    field_simp
    rfl
  have htr : ∑ i : Fin 15, X i i = 72 := by
    have h := congrArg QuadZ.eval X15_tr
    rw [QuadZ.eval_sumFin] at h
    simpa [X, QuadZ.eval] using h
  have hsum : ∑ i : Fin 15, ∑ j : Fin 15, X i j = 864 - 432 * Real.sqrt 2 := by
    have h := congrArg QuadZ.eval X15_sum
    rw [QuadZ.eval_sumFin] at h
    simp only [QuadZ.eval_sumFin] at h
    have hev : (⟨864, -432⟩ : QuadZ 2).eval = 864 - 432 * Real.sqrt 2 := by simp [QuadZ.eval]; ring
    simpa [X, hev] using h
  have hzero : ∀ i j : Fin 15, T_K33.Adj i j → X i j = 0 := by
    intro i j hadj
    simp [X, X15_z, hadj.ne, show adjTK33 i j = true from hadj, QuadZ.eval_zero]
  have hge := lovaszTheta_ge_of_primal_psd T_K33 X hpsd (by linarith) hzero
  rw [htr, hsum] at hge
  linarith

/-- Exact closed form `ϑ(G₁₅ᶜ) = ϑ(T(K_{3,3})) = 12 - 6√2`. -/
theorem lovaszTheta_T_K33_eq : lovaszTheta T_K33 = 12 - 6 * Real.sqrt 2 :=
  le_antisymm lovaszTheta_T_K33_le lovaszTheta_T_K33_ge

theorem lovaszTheta_G15_compl_eq : lovaszTheta G15ᶜ = 12 - 6 * Real.sqrt 2 := by
  simpa [G15, compl_compl] using lovaszTheta_T_K33_eq

/-! ## Dual and primal certificates for `ϑ(G₁₅) = (5 + √13) / 2` -/

/-! `8 * YG` in `ℤ[√13]` -/
private def YG8_z (i j : Fin 15) : QuadZ 13 :=
  if i == j then ⟨8, 0⟩
  else if adjTK33 i j then ⟨8, 0⟩
  else
    if i.val < 6 && j.val < 6 then ⟨-6, 2⟩
    else if 6 ≤ i.val && 6 ≤ j.val then ⟨-5, 1⟩
    else ⟨-4, 0⟩

private def DG8_z (i j : Fin 15) : QuadZ 13 :=
  QuadZ.sub (if i == j then ⟨20, 4⟩ else QuadZ.zero 13) (YG8_z i j)

private def wDG : Fin 9 → QuadZ 13 :=
  ![⟨7803, 2601⟩, ⟨48, (-6 : ℤ)⟩, ⟨(-136 : ℤ), 272⟩, ⟨289, 289⟩, ⟨867, 867⟩, ⟨9537, 867⟩, ⟨28611, 2601⟩, ⟨28611, 2601⟩, ⟨85833, 7803⟩]

private def vDG : Fin 9 → Fin 15 → QuadZ 13 :=
![  ![⟨4, 0⟩, ⟨(-11 : ℤ), 3⟩, ⟨(-11 : ℤ), 3⟩, ⟨6, (-2 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨6, (-2 : ℤ)⟩, ⟨(-3 : ℤ), 1⟩, ⟨(-3 : ℤ), 1⟩, ⟨(-3 : ℤ), 1⟩, ⟨(-3 : ℤ), 1⟩, ⟨(-3 : ℤ), 1⟩, ⟨(-3 : ℤ), 1⟩],
  ![⟨0, 0⟩, ⟨102, 0⟩, ⟨60, (-18 : ℤ)⟩, ⟨(-54 : ℤ), 6⟩, ⟨(-54 : ℤ), 6⟩, ⟨(-54 : ℤ), 6⟩, ⟨(-22 : ℤ), 10⟩, ⟨(-22 : ℤ), 10⟩, ⟨(-22 : ℤ), 10⟩, ⟨(-5 : ℤ), (-7 : ℤ)⟩, ⟨(-5 : ℤ), (-7 : ℤ)⟩, ⟨(-5 : ℤ), (-7 : ℤ)⟩, ⟨27, (-3 : ℤ)⟩, ⟨27, (-3 : ℤ)⟩, ⟨27, (-3 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨18, 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩, ⟨2, (-2 : ℤ)⟩, ⟨2, (-2 : ℤ)⟩, ⟨2, (-2 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨2, (-2 : ℤ)⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩, ⟨2, (-2 : ℤ)⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩, ⟨2, (-2 : ℤ)⟩, ⟨(-1 : ℤ), 1⟩, ⟨(-1 : ℤ), 1⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨0, 0⟩, ⟨1, (-1 : ℤ)⟩, ⟨(-1 : ℤ), 1⟩, ⟨0, 0⟩, ⟨1, (-1 : ℤ)⟩, ⟨(-1 : ℤ), 1⟩, ⟨0, 0⟩, ⟨1, (-1 : ℤ)⟩, ⟨(-1 : ℤ), 1⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨0, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨(-2 : ℤ), 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨0, 0⟩, ⟨(-1 : ℤ), 0⟩, ⟨1, 0⟩]]

private theorem DG_factor :
    ∀ i j : Fin 15,
      QuadZ.sumFin (fun k : Fin 9 => QuadZ.mul (wDG k) (QuadZ.mul (vDG k i) (vDG k j))) =
        QuadZ.smul 10404 (DG8_z i j) := by
  decide

private theorem wDG_nonneg : ∀ k : Fin 9, 0 ≤ (wDG k).eval := by
  have hs13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13pos : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  intro k
  fin_cases k <;> simp only [wDG, QuadZ.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> push_cast <;> nlinarith

theorem lovaszTheta_G15_le : lovaszTheta G15 ≤ (5 + Real.sqrt 13) / 2 := by
  have h13pos : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  have htpos : 0 < (5 + Real.sqrt 13) / 2 := by linarith
  refine lovaszTheta_le_of_dual_sum_outer G15 (fun i j => (YG8_z i j).eval / 8) ((5 + Real.sqrt 13) / 2) htpos
    (fun i => by simp [YG8_z, QuadZ.eval])
    (fun i j hne hna => by
      have hadjT : adjTK33 i j = true := by
        cases h : adjTK33 i j
        · exfalso; exact hna ⟨hne, by simp [T_K33, h]⟩
        · rfl
      have hne' : (i == j) = false := beq_false_of_ne hne
      simp [YG8_z, hne', hadjT, QuadZ.eval])
    (fun k => (wDG k).eval / (83232 : ℝ))
    (fun k => div_nonneg (wDG_nonneg k) (by norm_num))
    (fun k i => (vDG k i).eval) ?_
  intro i j
  have h := congrArg QuadZ.eval (DG_factor i j)
  rw [QuadZ.eval_sumFin, QuadZ.eval_smul] at h
  simp only [QuadZ.eval_mul] at h
  have hdiv : ∑ k : Fin 9, (wDG k).eval / (83232 : ℝ) * ((vDG k i).eval * (vDG k j).eval) =
      (DG8_z i j).eval / 8 := by
    have hsum : (∑ k : Fin 9, (wDG k).eval / (83232 : ℝ) * ((vDG k i).eval * (vDG k j).eval)) =
        (∑ k : Fin 9, (wDG k).eval * ((vDG k i).eval * (vDG k j).eval)) / (83232 : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h]
    push_cast
    field_simp
    ring
  rw [hdiv]
  simp only [DG8_z, QuadZ.eval_sub]
  by_cases hij : i = j
  · subst j
    simp [QuadZ.eval]; ring
  · have hne' : (i == j) = false := beq_false_of_ne hij
    simp [hij, hne', QuadZ.eval_zero]; ring

/-! `2808 * XG` in `ℤ[√13]` -/
private def XG_z (i j : Fin 15) : QuadZ 13 :=
  if i == j then
    if i.val < 6 then ⟨234, -18⟩ else ⟨156, 12⟩
  else if adjTK33 i j then
    if i.val < 6 && j.val < 6 then ⟨78, -6⟩
    else if 6 ≤ i.val && 6 ≤ j.val then ⟨78, 6⟩
    else ⟨0, 36⟩
  else QuadZ.zero 13

private def wXG : Fin 6 → QuadZ 13 :=
  ![⟨78, (-6 : ℤ)⟩, ⟨78, (-6 : ℤ)⟩, ⟨78, (-6 : ℤ)⟩, ⟨13, (-1 : ℤ)⟩, ⟨39, (-3 : ℤ)⟩, ⟨312, 24⟩]

private def vXG : Fin 6 → Fin 15 → QuadZ 13 :=
![  ![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨2, 2⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩, ⟨2, 2⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩, ⟨2, 2⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨(-6 : ℤ), 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨(-1 : ℤ), (-1 : ℤ)⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]]

private theorem XG_factor :
    ∀ i j : Fin 15,
      QuadZ.sumFin (fun k : Fin 6 => QuadZ.mul (wXG k) (QuadZ.mul (vXG k i) (vXG k j))) =
        QuadZ.smul 12 (XG_z i j) := by
  decide

private theorem XG_tr : QuadZ.sumFin (fun i : Fin 15 => XG_z i i) = ⟨2808, 0⟩ := by decide
private theorem XG_sum :
    QuadZ.sumFin (fun i : Fin 15 => QuadZ.sumFin (fun j : Fin 15 => XG_z i j)) = ⟨7020, 1404⟩ := by
  decide

private theorem wXG_nonneg : ∀ k : Fin 6, 0 ≤ (wXG k).eval := by
  have hs13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h13pos : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  intro k
  fin_cases k <;> simp only [wXG, QuadZ.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> push_cast <;> nlinarith

theorem lovaszTheta_G15_ge : (5 + Real.sqrt 13) / 2 ≤ lovaszTheta G15 := by
  let X : Matrix (Fin 15) (Fin 15) ℝ := fun i j => (XG_z i j).eval
  have hpsd : X.PosSemidef := by
    refine posSemidef_of_sum_outer X
      (fun k => (wXG k).eval / (12 : ℝ))
      (fun k => div_nonneg (wXG_nonneg k) (by norm_num))
      (fun k i => (vXG k i).eval) ?_
    intro i j
    have h := congrArg QuadZ.eval (XG_factor i j)
    rw [QuadZ.eval_sumFin, QuadZ.eval_smul] at h
    simp only [QuadZ.eval_mul] at h
    have hsum : (∑ k : Fin 6, (wXG k).eval / (12 : ℝ) * ((vXG k i).eval * (vXG k j).eval)) =
        (∑ k : Fin 6, (wXG k).eval * ((vXG k i).eval * (vXG k j).eval)) / (12 : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h]
    push_cast
    field_simp
    rfl
  have htr : ∑ i : Fin 15, X i i = 2808 := by
    have h := congrArg QuadZ.eval XG_tr
    rw [QuadZ.eval_sumFin] at h
    simpa [X, QuadZ.eval] using h
  have hsum : ∑ i : Fin 15, ∑ j : Fin 15, X i j = 7020 + 1404 * Real.sqrt 13 := by
    have h := congrArg QuadZ.eval XG_sum
    rw [QuadZ.eval_sumFin] at h
    simp only [QuadZ.eval_sumFin] at h
    have hev : (⟨7020, 1404⟩ : QuadZ 13).eval = 7020 + 1404 * Real.sqrt 13 := by simp [QuadZ.eval]
    simpa [X, hev] using h
  have hzero : ∀ i j : Fin 15, G15.Adj i j → X i j = 0 := by
    intro i j hadj
    have hbf : adjTK33 i j = false := by
      cases h : adjTK33 i j
      · rfl
      · exact absurd h hadj.2
    simp [X, XG_z, hadj.1, hbf, QuadZ.eval_zero]
  have hge := lovaszTheta_ge_of_primal_psd G15 X hpsd (by linarith) hzero
  rw [htr, hsum] at hge
  linarith

/-- Exact closed form `ϑ(G₁₅) = (5 + √13) / 2`. -/
theorem lovaszTheta_G15_eq : lovaszTheta G15 = (5 + Real.sqrt 13) / 2 :=
  le_antisymm lovaszTheta_G15_le lovaszTheta_G15_ge

/-- Theorem 1 (`thm:G15`): Closed-form 15-vertex witness certifying `s* ≤ 30` and `n₀ ≤ 15`. -/
theorem theorem_G15 :
    indepNumber G15 = 4 ∧
    shannonCapacity G15 = 4 ∧
    haemersMinrank (ZMod 3) G15 = 4 ∧
    lovaszTheta G15ᶜ = 12 - 6 * Real.sqrt 2 ∧
    lovaszTheta G15 = (5 + Real.sqrt 13) / 2 ∧
    shannonCapacity G15 * shannonCapacity G15ᶜ ≤ 48 - 24 * Real.sqrt 2 ∧
    48 - 24 * Real.sqrt 2 < 15 ∧
    (15 : ℝ) ≤ indepNumber (strongProd G15 G15ᶜ) ∧
    (31 : ℝ) / 4 ≤ shannonCapacity (disjointUnionGraph G15 G15ᶜ) ∧
    16 - 6 * Real.sqrt 2 < (31 : ℝ) / 4 ∧
    shannonCapacity G15 + shannonCapacity G15ᶜ ≤ 16 - 6 * Real.sqrt 2 := by
  obtain ⟨hα, hΘ, hmr⟩ := G15_alpha_capacity_minrank
  have hθc : lovaszTheta G15ᶜ = 12 - 6 * Real.sqrt 2 := lovaszTheta_G15_compl_eq
  have hθ : lovaszTheta G15 = (5 + Real.sqrt 13) / 2 := lovaszTheta_G15_eq
  have hΘc_le : shannonCapacity G15ᶜ ≤ 12 - 6 * Real.sqrt 2 := by
    rw [← hθc]; exact shannonCapacity_le_lovaszTheta G15ᶜ
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hdiag : (15 : ℝ) ≤ indepNumber (strongProd G15 G15ᶜ) := by
    have hd : 15 ≤ indepNumber (strongProd G15 G15ᶜ) := by
      simpa only [G15, compl_compl, Fintype.card_fin] using diagonal_product_indep_ge T_K33
    exact_mod_cast hd
  have hunion : (31 : ℝ) / 4 ≤ shannonCapacity (disjointUnionGraph G15 G15ᶜ) := by
    have h := unbalanced_binomial_lower_of_indep G15 G15ᶜ (a := 4) (P := 15)
      (by norm_num) (by simp [hα]) (by norm_num) hdiag (by norm_num)
    linarith
  refine ⟨hα, hΘ, hmr, hθc, hθ, ?_, ?_, hdiag, hunion, ?_, ?_⟩
  · rw [hΘ]; linarith
  · nlinarith
  · nlinarith
  · rw [hΘ]; linarith

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
