import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.CitedInputs

/-!
# Theorem 5 Support: Efron–Stein and Chebyshev

Establishes the foundational inequalities for `thm:all-length-conc` (Theorem 5):
1. `efron_stein_vertex_blocks`: Asymmetric Efron–Stein inequality on the vertex-exposure
   filtration of `TournamentBits n`: `Var(f) ≤ E[∑_v (f - f_v)^2]`.
2. `chebyshev_randomTournament`: Chebyshev's inequality `P(|f - E f| > z) ≤ Var(f) / z²`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### 1. Asymmetric Efron–Stein inequality and Chebyshev on `TournamentBits n` -/

/-- Chebyshev's inequality on `TournamentBits n`: for `z > 0`,
    `P(|f - E f| > z) ≤ Var(f) / z²`. -/
theorem chebyshev_randomTournament {n : ℕ} (f : TournamentBits n → ℝ) {z : ℝ} (hz : 0 < z) :
    randomTournamentProb n (fun ori => |f ori - randomTournamentExpect n f| > z) ≤
      randomTournamentVar n f / z ^ 2 := by
  unfold randomTournamentProb randomTournamentVar randomTournamentExpect
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  set μ := (∑ ori : TournamentBits n, f ori) / (Fintype.card (TournamentBits n) : ℝ)
  set B := Finset.univ.filter (fun ori : TournamentBits n => |f ori - μ| > z)
  have h1 : (B.card : ℝ) * z ^ 2 ≤ ∑ ori ∈ B, (f ori - μ) ^ 2 := by
    calc (B.card : ℝ) * z ^ 2 = ∑ _ori ∈ B, z ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ori ∈ B, (f ori - μ) ^ 2 := by
        apply Finset.sum_le_sum; intro ori hori
        have hgt : z < |f ori - μ| := (Finset.mem_filter.mp hori).2
        have hsq := sq_le_sq' (by linarith [abs_nonneg (f ori - μ)]) hgt.le
        simpa [sq_abs] using hsq
  have h2 : ∑ ori ∈ B, (f ori - μ) ^ 2 ≤ ∑ ori : TournamentBits n, (f ori - μ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hM : (0 : ℝ) < (Fintype.card (TournamentBits n) : ℝ) := by positivity
  nlinarith

/-- The cited predictor form of Efron–Stein transfers from independent uniform rows
by discarding all entries at or below the diagonal. The unused entries contribute
the same multiplicity to every tournament orientation. -/
theorem efron_stein_vertex_blocks
    (hES : InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap.EfronStein)
    {n : ℕ} (f : TournamentBits n → ℝ) (fv : Fin n → TournamentBits n → ℝ)
    (hdep : ∀ v ori₁ ori₂,
      (∀ e : { p : Fin n × Fin n // p.1 < p.2 }, e.1.1 ≠ v → e.1.2 ≠ v → ori₁ e = ori₂ e) →
      fv v ori₁ = fv v ori₂) :
    randomTournamentVar n f ≤
      randomTournamentExpect n (fun ori => ∑ v : Fin n, (f ori - fv v ori) ^ 2) := by
  let O := Fin n → Bool
  let N := {p : Fin n × Fin n // ¬ p.1 < p.2}
  let proj (ω : Fin n → O) : TournamentBits n := fun e => ω e.1.1 e.1.2
  let split : (Fin n → O) ≃ TournamentBits n × (N → Bool) :=
    { toFun := fun ω => (proj ω, fun a => ω a.1.1 a.1.2)
      invFun := fun a u v => if h : u < v then a.1 ⟨(u, v), h⟩ else a.2 ⟨(u, v), h⟩
      left_inv := by
        intro ω
        funext u v
        dsimp [proj]
        split_ifs <;> rfl
      right_inv := by
        intro a
        apply Prod.ext
        · funext e
          dsimp [proj]
          rw [dif_pos e.2]
        · funext e
          dsimp
          rw [dif_neg e.2] }
  let weight (_ : Fin n) (_ : O) : ℝ := 1 / (Fintype.card O : ℝ)
  have hw0 (j : Fin n) (o : O) : 0 ≤ weight j o := by dsimp [weight]; positivity
  have hw1 (j : Fin n) : ∑ o, weight j o = 1 := by
    dsimp [weight]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel (by positivity)]
  have hw (ω : Fin n → O) : ∏ j, weight j (ω j) = 1 / (Fintype.card (Fin n → O) : ℝ) := by
    dsimp [weight]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    have hcard : Fintype.card (Fin n → O) = Fintype.card O ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
    exact congrArg (fun x : ℝ => 1 / x) (by exact_mod_cast hcard.symm)
  have hpush (g : TournamentBits n → ℝ) :
      ∑ ω : Fin n → O, (∏ j, weight j (ω j)) * g (proj ω) = randomTournamentExpect n g := by
    simp_rw [hw]
    rw [← Finset.mul_sum]
    have hsum : ∑ ω : Fin n → O, g (proj ω) =
        (Fintype.card (N → Bool) : ℝ) * ∑ ori : TournamentBits n, g ori := by
      rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type, Finset.mul_sum]
      have hproj (a : TournamentBits n × (N → Bool)) : proj (split.symm a) = a.1 :=
        congrArg Prod.fst (split.apply_symm_apply a)
      simp_rw [hproj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin n → O) : ℝ) =
        (Fintype.card (TournamentBits n) : ℝ) * (Fintype.card (N → Bool) : ℝ) := by
      exact_mod_cast (Fintype.card_congr split).trans (Fintype.card_prod _ _)
    rw [hsum, hcard]
    unfold randomTournamentExpect
    field_simp [show (Fintype.card (TournamentBits n) : ℝ) ≠ 0 by positivity,
      show (Fintype.card (N → Bool) : ℝ) ≠ 0 by positivity]
  have hindep (j : Fin n) (ω : Fin n → O) (o : O) : fv j (proj (Function.update ω j o)) = fv j (proj ω) := by
    apply hdep j
    intro e he _
    change (Function.update ω j o) e.1.1 e.1.2 = ω e.1.1 e.1.2
    rw [Function.update_of_ne he]
  have hbound := hES n O weight hw0 hw1 (fun ω => f (proj ω)) (fun j ω => fv j (proj ω)) hindep
  rw [hpush f, hpush (fun ω => (f ω - randomTournamentExpect n f) ^ 2)] at hbound
  have hdev (j : Fin n) : (∑ ω : Fin n → O, (∏ k, weight k (ω k)) * (f (proj ω) - fv j (proj ω)) ^ 2) =
      randomTournamentExpect n (fun ω => (f ω - fv j ω) ^ 2) :=
    hpush (fun ω => (f ω - fv j ω) ^ 2)
  simp_rw [hdev] at hbound
  calc
    randomTournamentVar n f ≤ ∑ j : Fin n, randomTournamentExpect n (fun ω => (f ω - fv j ω) ^ 2) := hbound
    _ = _ := by
      unfold randomTournamentExpect
      rw [← Finset.sum_div, Finset.sum_comm]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
