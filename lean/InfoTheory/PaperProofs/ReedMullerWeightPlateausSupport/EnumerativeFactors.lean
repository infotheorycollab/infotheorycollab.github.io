import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Monoid
import Lean.Util.CollectAxioms

/-! Fixed-rank products in the Gaussian and Sloane–Berlekamp counts. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Finset
open scoped Topology BigOperators

noncomputable def normalizedDyadicFactor (m a : ℕ) (b : ℝ) : ℝ :=
  ((2:ℝ)^(m-a)-1) / (2^m*b)

theorem normalizedDyadicFactor_tendsto (a : ℕ) {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun m => normalizedDyadicFactor m a b) atTop (𝓝 (1/(2^a*b))) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have h := ((tendsto_inv_atTop_zero.comp hp).const_sub (1/(2^a:ℝ))).div_const b
  simp only [sub_zero, div_div, one_div] at h ⊢
  rw [show ((2:ℝ)^a)⁻¹ / b = (2^a * b)⁻¹ by field_simp [hb]] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop a] with m hm
  have he : (2:ℝ)^m = (2:ℝ)^a * (2:ℝ)^(m-a) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  dsimp only [Function.comp_apply, normalizedDyadicFactor]
  rw [show (2:ℝ)^(m-a) = (2:ℝ)^m / (2:ℝ)^a by rw [he]; field_simp]
  field_simp [hb]

noncomputable def gaussianTwo (m k : ℕ) : ℝ :=
  ∏ i ∈ range k, ((2:ℝ)^(m-i)-1)/(2^(i+1)-1)

noncomputable def quadraticLowWeightEnumerator (m k : ℕ) : ℝ :=
  (2:ℝ)^(k*(k+1)) *
    ∏ i ∈ range k, (((2:ℝ)^(m-2*i)-1)*((2:ℝ)^(m-(2*i+1))-1))/(4^(i+1)-1)

theorem gaussianTwo_normalized_tendsto (k : ℕ) :
    Tendsto (fun m => gaussianTwo m k / (2:ℝ)^(k*m)) atTop
      (𝓝 (∏ i ∈ range k, 1/((2:ℝ)^i*(2^(i+1)-1)))) := by
  have h (i : ℕ) :
      Tendsto (fun m => normalizedDyadicFactor m i (2^(i+1)-1)) atTop
        (𝓝 (1/((2:ℝ)^i*(2^(i+1)-1)))) := by
    apply normalizedDyadicFactor_tendsto
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ i+1 by omega)
    rw [pow_one] at hp
    linarith
  have hp := tendsto_finsetProd (range k) (fun i _ => h i)
  apply hp.congr'
  exact Eventually.of_forall fun m => by
    dsimp only [normalizedDyadicFactor, gaussianTwo]
    rw [show (2:ℝ)^(k*m) = ∏ _i ∈ range k,(2:ℝ)^m by
      rw [Finset.prod_const,Finset.card_range,← pow_mul,mul_comm]]
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [div_div,mul_comm _ ((2:ℝ)^m)])

theorem quadraticLowWeightEnumerator_normalized_tendsto (k : ℕ) :
    Tendsto (fun m => quadraticLowWeightEnumerator m k / (2:ℝ)^(2*k*m)) atTop
      (𝓝 ((2:ℝ)^(k*(k+1)) *
        ∏ i ∈ range k, (1/((2:ℝ)^(2*i)*(4^(i+1)-1))) * (1/(2:ℝ)^(2*i+1)))) := by
  have h₁ (i : ℕ) :
      Tendsto (fun m => normalizedDyadicFactor m (2*i) (4^(i+1)-1)) atTop
        (𝓝 (1/((2:ℝ)^(2*i)*(4^(i+1)-1)))) := by
    apply normalizedDyadicFactor_tendsto
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (show 1 ≤ i+1 by omega)
    rw [pow_one] at hp
    linarith
  have h₂ (i : ℕ) :
      Tendsto (fun m => normalizedDyadicFactor m (2*i+1) 1) atTop
        (𝓝 (1/(2:ℝ)^(2*i+1))) := by
    simpa only [mul_one] using normalizedDyadicFactor_tendsto (2*i+1) (one_ne_zero : (1:ℝ) ≠ 0)
  have h := (tendsto_finsetProd (range k) (fun i _ => (h₁ i).mul (h₂ i))).const_mul
    ((2:ℝ)^(k*(k+1)))
  refine h.congr' (Eventually.of_forall fun m => ?_)
  dsimp only [normalizedDyadicFactor, quadraticLowWeightEnumerator]
  rw [mul_div_assoc, show (2:ℝ)^(2*k*m) = ∏ _i ∈ range k, ((2:ℝ)^m)^2 by
    rw [Finset.prod_const,Finset.card_range,← pow_mul,← pow_mul]
    congr 1
    ring]
  rw [← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (show 1 ≤ i+1 by omega)
  rw [pow_one] at hp
  field_simp [show (4:ℝ)^(i+1)-1 ≠ 0 by linarith] <;> ring

open Lean in
run_cmd do
  for name in #[``normalizedDyadicFactor_tendsto, ``gaussianTwo_normalized_tendsto,
      ``quadraticLowWeightEnumerator_normalized_tendsto] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
