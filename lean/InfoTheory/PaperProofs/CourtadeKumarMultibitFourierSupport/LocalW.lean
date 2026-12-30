import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.FreeCoord
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Box2

/-!
# Lemma 6 (local level-one comparison)

If `B` is a subcube of codimension two and `0 < d = Pr(A Δ B) < 1/4`, then
`W(A) - a(a + 1/4) ≤ -d (1/4 - d (1 + 2 ln(2/d)))`.
-/

open scoped BigOperators
open Real InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

theorem bitEq_eq (s b : Fin 2) : bitEq s b = (1 + sgn s * sgn b) / 2 := by
  fin_cases s <;> fin_cases b <;> simp [bitEq, sgn] <;> norm_num

theorem ind_subcube_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (σ x : Cube n) :
    ind (subcube {i, j} σ) x = bitEq (σ i) (x i) * bitEq (σ j) (x j) := by
  classical
  rw [ind_subcube, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_pair hij]

theorem one_add_sgn_mul_nonneg (s b : Fin 2) : 0 ≤ 1 + sgn s * sgn b := by
  rcases sgn_eq_one_or s with h | h <;> rcases sgn_eq_one_or b with h' | h' <;>
    rw [h, h'] <;> norm_num

theorem one_sub_sgn_mul_nonneg (s b : Fin 2) : 0 ≤ 1 - sgn s * sgn b := by
  rcases sgn_eq_one_or s with h | h <;> rcases sgn_eq_one_or b with h' | h' <;>
    rw [h, h'] <;> norm_num

/-- The symmetric difference measure `d = E[(1_A - 1_B)²]`. -/
noncomputable def symmDiff {n : ℕ} (A B : Finset (Cube n)) : ℝ :=
  avg (fun x => (ind A x - ind B x) ^ 2)

theorem ind_sub_ind_vals {n : ℕ} (A B : Finset (Cube n)) (x : Cube n) :
    ind A x - ind B x = -1 ∨ ind A x - ind B x = 0 ∨ ind A x - ind B x = 1 := by
  unfold ind; split_ifs <;> norm_num

/-- The local algebra of Lemma 6. -/
theorem localW_algebra {α β γ δ a d si sj : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hα4 : α ≤ 1 / 4) (ha : α + β + γ + δ = a)
    (hsi : si ^ 2 = (α + β - γ - δ) ^ 2) (hsj : sj ^ 2 = (α - β + γ - δ) ^ 2)
    (hd : d = a + 1 / 4 - 2 * α) (hd4 : d < 1 / 4) :
    si ^ 2 + sj ^ 2 - a * (a + 1 / 4) ≤ -d / 4 + d ^ 2 := by
  rw [hsi, hsj]
  have h1 : 0 ≤ 1 - 4 * (1 / 4 - α + δ) := by nlinarith
  nlinarith [mul_nonneg hβ hγ, mul_nonneg hδ h1, mul_nonneg hδ hβ, mul_nonneg hδ hγ]

/-- **Lemma 6 (local level-one comparison).** -/
theorem localW {n : ℕ} (A : Finset (Cube n)) {i j : Fin n} (hij : i ≠ j) (σ : Cube n)
    (hd0 : 0 < symmDiff A (subcube {i, j} σ)) (hd : symmDiff A (subcube {i, j} σ) < 1 / 4) :
    W A - mass A * (mass A + 1 / 4) ≤
      -symmDiff A (subcube {i, j} σ) * (1 / 4 - symmDiff A (subcube {i, j} σ) *
        (1 + 2 * Real.log (2 / symmDiff A (subcube {i, j} σ)))) := by
  classical
  set B := subcube {i, j} σ
  set d := symmDiff A B with hd_def
  set yi : Cube n → ℝ := fun x => sgn (σ i) * sgn (x i)
  set yj : Cube n → ℝ := fun x => sgn (σ j) * sgn (x j)
  have hB : ∀ x, ind B x = (1 + yi x) * (1 + yj x) / 4 := fun x => by
    simp only [B, yi, yj]; rw [ind_subcube_pair hij, bitEq_eq, bitEq_eq]; ring
  set α := avg (fun x => ind A x * ((1 + yi x) * (1 + yj x) / 4))
  set β := avg (fun x => ind A x * ((1 + yi x) * (1 - yj x) / 4))
  set γ := avg (fun x => ind A x * ((1 - yi x) * (1 + yj x) / 4))
  set δ := avg (fun x => ind A x * ((1 - yi x) * (1 - yj x) / 4))
  have hpi := one_add_sgn_mul_nonneg (σ i)
  have hmi := one_sub_sgn_mul_nonneg (σ i)
  have hpj := one_add_sgn_mul_nonneg (σ j)
  have hmj := one_sub_sgn_mul_nonneg (σ j)
  have hα0 : 0 ≤ α := avg_nonneg fun x =>
    mul_nonneg (ind_nonneg A x) (div_nonneg (mul_nonneg (hpi _) (hpj _)) (by norm_num))
  have hβ0 : 0 ≤ β := avg_nonneg fun x =>
    mul_nonneg (ind_nonneg A x) (div_nonneg (mul_nonneg (hpi _) (hmj _)) (by norm_num))
  have hγ0 : 0 ≤ γ := avg_nonneg fun x =>
    mul_nonneg (ind_nonneg A x) (div_nonneg (mul_nonneg (hmi _) (hpj _)) (by norm_num))
  have hδ0 : 0 ≤ δ := avg_nonneg fun x =>
    mul_nonneg (ind_nonneg A x) (div_nonneg (mul_nonneg (hmi _) (hmj _)) (by norm_num))
  have hmB : mass B = 1 / 4 := by
    simp only [B]; rw [mass_subcube, Finset.card_pair hij]; norm_num
  have hα4 : α ≤ 1 / 4 := by
    rw [← hmB]; unfold mass
    refine avg_mono fun x => ?_
    rw [hB]
    have := ind_le_one A x
    have h0 : 0 ≤ (1 + yi x) * (1 + yj x) / 4 :=
      div_nonneg (mul_nonneg (hpi _) (hpj _)) (by norm_num)
    nlinarith
  have ha : α + β + γ + δ = mass A := by
    simp only [α, β, γ, δ]
    rw [← avg_add, ← avg_add, ← avg_add]; unfold mass; congr 1; funext x; ring
  have hcoef : ∀ (l : Fin n), avg (fun x => ind A x * (sgn (σ l) * sgn (x l))) =
      sgn (σ l) * coef A l := fun l => by
    rw [show (fun x => ind A x * (sgn (σ l) * sgn (x l))) =
      fun x => sgn (σ l) * (ind A x * sgn (x l)) from funext fun x => by ring, avg_mul_left]
    rfl
  have hsi : coef A i ^ 2 = (α + β - γ - δ) ^ 2 := by
    have : α + β - γ - δ = sgn (σ i) * coef A i := by
      rw [← hcoef]; simp only [α, β, γ, δ]
      rw [← avg_add, ← avg_sub, ← avg_sub]; congr 1; funext x; simp only [yi, yj]; ring
    rw [this, mul_pow, sgn_sq, one_mul]
  have hsj : coef A j ^ 2 = (α - β + γ - δ) ^ 2 := by
    have : α - β + γ - δ = sgn (σ j) * coef A j := by
      rw [← hcoef]; simp only [α, β, γ, δ]
      rw [← avg_sub, ← avg_add, ← avg_sub]; congr 1; funext x; simp only [yi, yj]; ring
    rw [this, mul_pow, sgn_sq, one_mul]
  have hdα : d = mass A + 1 / 4 - 2 * α := by
    rw [hd_def, symmDiff, ← hmB]; unfold mass; simp only [α]
    rw [← avg_mul_left, ← avg_add, ← avg_sub]; congr 1; funext x
    rw [← hB]
    have h1 := ind_sq A x; have h2 := ind_sq B x
    nlinarith
  have hloc := localW_algebra hα0 hβ0 hγ0 hδ0 hα4 ha hsi hsj hdα hd
  -- the free coordinates
  set U := (Finset.univ.erase i).erase j
  have hfree := free_coords (fun x => ind A x - ind B x) (ind_sub_ind_vals A B) U hd0
  have hU : ∀ l ∈ U, avg (fun x => (ind A x - ind B x) * sgn (x l)) = coef A l := by
    intro l hl
    simp only [U, Finset.mem_erase] at hl
    have hcB : coef B l = 0 := by
      simp only [B]; rw [coef_subcube]
      simp [hl.1, hl.2.1]
    rw [show (fun x => (ind A x - ind B x) * sgn (x l)) =
      fun x => ind A x * sgn (x l) - ind B x * sgn (x l) from funext fun x => by ring, avg_sub]
    change coef A l - coef B l = coef A l
    rw [hcB, sub_zero]
  rw [Finset.sum_congr rfl fun l hl => by rw [hU l hl]] at hfree
  have hW : W A = coef A i ^ 2 + coef A j ^ 2 + ∑ l ∈ U, coef A l ^ 2 :=
    sum_split2 (fun l => coef A l ^ 2) hij
  rw [hW]
  change ∑ l ∈ U, coef A l ^ 2 ≤ 2 * d ^ 2 * Real.log (2 / d) at hfree
  nlinarith

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
