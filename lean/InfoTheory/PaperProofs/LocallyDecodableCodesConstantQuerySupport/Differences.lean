import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Singletons

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/- Adapted from Ldc3QueryBlocklengthBoundsSupport/Degree2Cover. -/
lemma cosh_le_exp_half_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  simpa only [Real.cosh_eq] using Real.cosh_le_exp_half_sq x

/-- Finite-sum McDiarmid MGF bound: if `V : (Fin K → Bool) → ℝ` has bounded differences
    `|V(b) - V(b')| ≤ 2 m` whenever `b, b'` differ in one coordinate (`m ≥ 0`), then for all `s ≥ 0`:
    `E_unif[exp(s (V(b) - μ_V))] ≤ exp(s^2 m^2 K / 2)`. -/
lemma mcdiarmid_mgf_le {K : ℕ} (V : (Fin K → Bool) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hdiff : ∀ (b : Fin K → Bool) (i : Fin K), |V b - V (Function.update b i (!b i))| ≤ 2 * m)
    {s : ℝ} (hs : 0 ≤ s) :
    let μ := (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K
    (∑ b : Fin K → Bool, Real.exp (s * (V b - μ))) / (2 : ℝ) ^ K ≤
      Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by
  induction K with
  | zero =>
    intro μ
    have hμ : μ = V (fun i => i.elim0) := by
      simp only [μ, pow_zero, div_one]
      rw [Finset.sum_eq_single (fun i => i.elim0)]
      · intro b _ hne; exfalso; exact hne (by ext i; exact i.elim0)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, pow_zero, div_one]
    rw [Finset.sum_eq_single (fun i => i.elim0)]
    · rw [hμ, sub_self, mul_zero, Real.exp_zero]
    · intro b _ hne; exfalso; exact hne (by ext i; exact i.elim0)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ K ih =>
    intro μ
    -- Split off coordinate 0: V0(b') = V(Fin.cons false b'), V1(b') = V(Fin.cons true b')
    let V0 : (Fin K → Bool) → ℝ := fun b' => V (Fin.cons false b')
    let V1 : (Fin K → Bool) → ℝ := fun b' => V (Fin.cons true b')
    let μ0 : ℝ := (∑ b' : Fin K → Bool, V0 b') / (2 : ℝ) ^ K
    let μ1 : ℝ := (∑ b' : Fin K → Bool, V1 b') / (2 : ℝ) ^ K
    -- Bijection Bool × (Fin K → Bool) ≃ (Fin (K + 1) → Bool)
    let e : (Bool × (Fin K → Bool)) ≃ (Fin (K + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun b => (b 0, fun i => b i.succ)
        left_inv := fun ⟨c, b'⟩ => by ext <;> simp
        right_inv := fun b => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hμ_eq : μ = (μ0 + μ1) / 2 := by
      simp only [μ, μ0, μ1]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      simp only [e, Equiv.coe_fn_mk, V0, V1]; ring
    have hdiff0 : ∀ (b' : Fin K → Bool) (i : Fin K),
        |V0 b' - V0 (Function.update b' i (!b' i))| ≤ 2 * m := by
      intro b' i
      have h := hdiff (Fin.cons (α := fun _ => Bool) false b') i.succ
      have hupd : Function.update (Fin.cons (α := fun _ => Bool) false b') i.succ
            (!(Fin.cons (α := fun _ => Bool) false b' i.succ)) =
          Fin.cons (α := fun _ => Bool) false (Function.update b' i (!b' i)) := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · intro k; by_cases hk : k = i <;> simp [hk, Fin.succ_inj]
      simpa [V0, hupd] using h
    have hdiff1 : ∀ (b' : Fin K → Bool) (i : Fin K),
        |V1 b' - V1 (Function.update b' i (!b' i))| ≤ 2 * m := by
      intro b' i
      have h := hdiff (Fin.cons (α := fun _ => Bool) true b') i.succ
      have hupd : Function.update (Fin.cons (α := fun _ => Bool) true b') i.succ
            (!(Fin.cons (α := fun _ => Bool) true b' i.succ)) =
          Fin.cons (α := fun _ => Bool) true (Function.update b' i (!b' i)) := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · intro k; by_cases hk : k = i <;> simp [hk, Fin.succ_inj]
      simpa [V1, hupd] using h
    have hΔ_le : |(μ0 - μ1) / 2| ≤ m := by
      have hsum_diff : |μ0 - μ1| ≤ 2 * m := by
        simp only [μ0, μ1, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
        calc |∑ b' : Fin K → Bool, (V0 b' - V1 b')|
            ≤ ∑ b' : Fin K → Bool, |V0 b' - V1 b'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b' : Fin K → Bool, (2 * m) := by
              apply Finset.sum_le_sum; intro b' _
              have h := hdiff (Fin.cons (α := fun _ => Bool) false b') 0
              have hupd : Function.update (Fin.cons (α := fun _ => Bool) false b') 0
                    (!(Fin.cons (α := fun _ => Bool) false b' 0)) =
                  Fin.cons (α := fun _ => Bool) true b' := by
                ext j; refine Fin.cases ?_ ?_ j <;> simp
              simpa [V0, V1, hupd] using h
          _ = 2 * m * (2 : ℝ) ^ K := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hih0 := ih V0 hdiff0
    have hih1 := ih V1 hdiff1
    set Δ := (μ0 - μ1) / 2
    have hsplit : (∑ b : Fin (K + 1) → Bool, Real.exp (s * (V b - μ))) / (2 : ℝ) ^ (K + 1) =
        (Real.exp (s * Δ) * ((∑ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ0))) / (2 : ℝ) ^ K) +
         Real.exp (-(s * Δ)) * ((∑ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ1))) / (2 : ℝ) ^ K)) / 2 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      simp only [e, Equiv.coe_fn_mk]
      have h0 : ∀ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ)) = Real.exp (s * Δ) * Real.exp (s * (V0 b' - μ0)) := by
        intro b'; rw [← Real.exp_add]; congr 1; simp only [Δ, hμ_eq]; ring
      have h1 : ∀ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ)) = Real.exp (-(s * Δ)) * Real.exp (s * (V1 b' - μ1)) := by
        intro b'; rw [← Real.exp_add]; congr 1; simp only [Δ, hμ_eq]; ring
      change (∑ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ)) +
              ∑ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ))) / ((2 : ℝ) ^ K * 2) = _
      simp_rw [h0, h1, ← Finset.mul_sum]; ring
    rw [hsplit]
    calc (Real.exp (s * Δ) * ((∑ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ0))) / (2 : ℝ) ^ K) +
          Real.exp (-(s * Δ)) * ((∑ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ1))) / (2 : ℝ) ^ K)) / 2
        ≤ (Real.exp (s * Δ) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) +
           Real.exp (-(s * Δ)) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2)) / 2 := by gcongr
      _ = ((Real.exp (s * Δ) + Real.exp (-(s * Δ))) / 2) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by ring
      _ ≤ Real.exp ((s * Δ) ^ 2 / 2) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by
          gcongr; exact cosh_le_exp_half_sq (s * Δ)
      _ ≤ Real.exp ((s * m) ^ 2 / 2) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by
          have hsq : Δ ^ 2 ≤ m ^ 2 := by nlinarith [sq_abs Δ, abs_nonneg Δ, hΔ_le, hm]
          have h1 : (s * Δ) ^ 2 ≤ (s * m) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_nonneg s]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h1 (by norm_num))) (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * m ^ 2 * ((K + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

open Lean in
run_cmd do
  for nm in #[``cosh_le_exp_half_sq, ``mcdiarmid_mgf_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
