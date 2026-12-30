import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Ring.Parity
import Lean.Util.CollectAxioms

/-! Threshold and divisibility calculations for the all-degree phase drop. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

private theorem phase_top_power {M : ℕ} (hM : 4 ≤ M) :
    ((1 : ℝ) - 1 / M) ^ (M-1) < 1/2 := by
  let t := ((M-1 : ℕ) : ℝ)
  have hM' : (4:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have ht : t = (M:ℝ)-1 := by dsimp [t]; exact Nat.cast_sub (by omega)
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have hM0 : (0:ℝ) < M := by linarith
  have hstrict := one_add_mul_self_lt_rpow_one_add
    ((by norm_num : (-1:ℝ) ≤ 0).trans (one_div_nonneg.mpr ht0.le))
    (one_div_ne_zero ht0.ne') ht1
  have hp : (2 : ℝ) < (1 + 1/t) ^ (M-1) := by
    dsimp [t] at *
    rw [Real.rpow_natCast] at hstrict
    have hz : t * (1/t) = 1 := by field_simp [show t ≠ 0 from ht0.ne']
    dsimp [t] at hz
    linarith only [hstrict, hz]
  have hinv : (1:ℝ) - 1 / M = (1 + 1/t)⁻¹ := by
    rw [ht]
    field_simp [hM0.ne', show (M:ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  rw [hinv, inv_pow]
  simpa only [one_div] using
    (inv_lt_inv₀ (lt_trans (by norm_num : (0:ℝ)<2) hp) (by norm_num)).mpr hp

private theorem phase_exponent_exists {M : ℕ} (hM : 4 ≤ M) :
    ∃ k : ℕ, ((1:ℝ) - 1/M)^k < 1/2 := ⟨M-1, phase_top_power hM⟩

noncomputable def phaseExponent {M : ℕ} (hM : 4 ≤ M) : ℕ :=
  Nat.find (phase_exponent_exists hM)

theorem phase_exponent_window {M : ℕ} (hM : 4 ≤ M) :
    let k := phaseExponent hM
    3 ≤ k ∧ k ≤ M-1 ∧
      ((1:ℝ)-1/M)/2 ≤ ((1:ℝ)-1/M)^k ∧ ((1:ℝ)-1/M)^k < 1/2 := by
  dsimp only
  let q : ℝ := 1 - 1/M
  let k := phaseExponent hM
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0:ℝ) < M := by linarith
  have hinv : (1:ℝ)/(M:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hM'
  have hq₀ : 3/4 ≤ q := by dsimp [q]; linarith
  have hq_le : q ≤ 1 := by dsimp [q]; linarith [one_div_pos.mpr hM0]
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq₀
  have hk : q^k < 1/2 := Nat.find_spec (phase_exponent_exists hM)
  have hk3 : 3 ≤ k := by
    by_contra! h
    have hq2 : (9:ℝ)/16 ≤ q^2 := by
      convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hq₀ 2 using 1 <;> norm_num
    have hle : q^2 ≤ q^k := pow_le_pow_of_le_one hq_pos.le hq_le (by omega)
    linarith
  refine ⟨hk3, Nat.find_min' (phase_exponent_exists hM) (phase_top_power hM), ?_, hk⟩
  have hprev : (1:ℝ)/2 ≤ q^(k-1) := le_of_not_gt
    (Nat.find_min (phase_exponent_exists hM) (by change k-1 < k; omega))
  have heq : k = (k-1)+1 := by omega
  calc
    q/2 = q * (1/2) := by ring
    _ ≤ q * q^(k-1) := mul_le_mul_of_nonneg_left hprev hq_pos.le
    _ = q^k := by conv_rhs => rw [heq, pow_succ]; exact mul_comm _ _

/-- The degree-two truncation of the binomial expansion modulo `M²`. -/
theorem square_dvd_one_sub_pow_error (M : ℤ) (k : ℕ) :
    M^2 ∣ (1-M)^k - (1-(k:ℤ)*M) := by
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨(1-M)*u+k, ?_⟩
      rw [pow_succ, Nat.cast_succ]
      calc
        _ = (1-M)*((1-M)^k - (1-(k:ℤ)*M)) + k*M^2 := by ring
        _ = _ := by rw [hu]; ring

/-- The modular obstruction after cancellation of the dyadic denominators. -/
theorem phase_square_obstruction {M : ℤ} (hM : 4 ≤ M) {k : ℕ}
    (hk : 3 ≤ k) (hkM : (k:ℤ) < M) :
    ¬ M^2 ∣ (M-1)^k-1 := by
  intro hd
  have hprod : (M-1)^k = (-1:ℤ)^k*(1-M)^k := by rw [← mul_pow]; congr 1; ring
  rw [hprod] at hd
  have hlin := square_dvd_one_sub_pow_error M k
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, one_mul] at hd
    have heven := hlin.sub hd
    have eq : (1-M)^k - (1-(k:ℤ)*M)-((1-M)^k-1) = M*k := by ring
    rw [eq] at heven
    obtain ⟨u, hu⟩ := heven
    have hiprod : M*(k:ℤ) = M*(M*u) := by rw [hu]; ring
    have hu' := mul_left_cancel₀ (show M ≠ 0 by omega) hiprod
    have hdvd : M ∣ (k : ℤ) := ⟨u, hu'⟩
    exact (not_le_of_gt hkM) (Int.le_of_dvd (by exact_mod_cast (show 0 < k by omega)) hdvd)
  · rw [ho.neg_one_pow, neg_one_mul] at hd
    have hodd := hlin.add hd
    have eq : (1-M)^k - (1-(k:ℤ)*M)+(-(1-M)^k-1) = M*k-2 := by ring
    rw [eq] at hodd
    have hdvd : M ∣ M*k-2 := (show M ∣ M^2 by exact dvd_pow_self M (by norm_num)).trans hodd
    have h2 := (show M ∣ M*k from dvd_mul_right M (k:ℤ)).sub hdvd
    have heq : M*(k:ℤ)-(M*k-2)=2 := by ring
    rw [heq] at h2
    have := Int.le_of_dvd (by norm_num : (0:ℤ)<2) h2
    omega

private theorem odd_dyadic_cross {a b i j : ℕ} (ha : Odd a) (hb : Odd b)
    (he : a * 2^i = b * 2^j) : i = j ∧ a = b := by
  have hle {a' b' i' j' : ℕ} (ha' : Odd a')
      (hx : a' * 2^i' = b' * 2^j') : j' ≤ i' := by
    by_contra! hlt
    have hz : j' = (j'-i')+i' := by omega
    rw [hz, pow_add, ← mul_assoc] at hx
    have hh := mul_right_cancel₀ (pow_ne_zero i' (by decide : (2:ℕ) ≠ 0)) hx
    have hd : 2 ∣ a' := by
      rw [hh]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    exact (Nat.not_even_iff_odd.mpr ha') (even_iff_two_dvd.mpr hd)
  have hp := le_antisymm (hle hb he.symm) (hle ha he)
  exact ⟨hp, mul_right_cancel₀ (pow_ne_zero i (by decide : (2:ℕ) ≠ 0)) (hp.symm ▸ he)⟩

/-- No member of the nonconstant Kasami--Tokura bias progression equals
the doubled bias of the phase-drop witness. -/
theorem phase_excludes_doubled_bias {s k μ : ℕ} (hs : 2 ≤ s) (hk : 3 ≤ k)
    (hkM : k < (2:ℕ)^s) (hμ : 1 ≤ μ) :
    let M := ((2:ℕ)^s : ℝ)
    2 * (1-1/M)^k ≠ 1 - 2/M + 2/(M * (2:ℝ)^μ) := by
  dsimp only
  let M : ℕ := 2^s
  let q : ℕ := 2^(s-1)-1
  let U : ℝ := (2:ℝ)^μ
  have hM : 4 ≤ M := by
    change 2^2 ≤ 2^s
    exact Nat.pow_le_pow_right (by decide) hs
  have hMpos : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hUpos : 0 < U := by positivity
  have hMsplit : M = 2*((2:ℕ)^(s-1)) := by
    have hseq : s = (s-1)+1 := by omega
    change 2^s = _
    conv_lhs => rw [hseq, pow_succ']
  have hqpos : 1 ≤ (2:ℕ)^(s-1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hMcoef : (M : ℝ) = 2*((q:ℝ)+1) := by
    have he : M = 2*(q+1) := by rw [hMsplit]; dsimp [q]; rw [Nat.sub_add_cancel hqpos]
    exact_mod_cast he
  intro he
  have hcastM : (M:ℝ) = (2:ℝ)^s := by dsimp [M]; norm_cast
  push_cast at he
  rw [← hcastM] at he
  change 2 * (1-1/(M:ℝ))^k = 1 - 2/(M:ℝ) + 2/((M:ℝ)*U) at he
  have he₁ : 1-1/(M:ℝ) = ((M-1:ℕ):ℝ)/(M:ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]
    field_simp [hMpos.ne'] <;> norm_num
  have he₂ : 1-2/(M:ℝ)+2/((M:ℝ)*U) =
      (2/(M:ℝ)) * (((q:ℝ)*U+1)/U) := by
    rw [hMcoef]
    field_simp <;> ring
  have he₃ : (M:ℝ)^k = (M:ℝ)*(M:ℝ)^(k-1) := by
    conv_lhs => rw [show k=(k-1)+1 by omega, pow_succ']
  rw [he₁, div_pow, he₃, he₂] at he
  have he' : ((M-1:ℕ):ℝ)^k / (M:ℝ)^(k-1) = ((q:ℝ)*U+1)/U := by
    apply mul_left_cancel₀ (div_ne_zero (by norm_num : (2:ℝ) ≠ 0) hMpos.ne')
    convert he using 1
    field_simp <;> ring
  have hc := (div_eq_div_iff (pow_ne_zero _ hMpos.ne') hUpos.ne').mp he'
  have hcast : ((M-1)^k)*2^μ = (q*2^μ+1)*M^(k-1) := by
    dsimp [U] at hc
    exact_mod_cast hc
  have hodd₁ : Odd ((M-1)^k) := by
    apply Odd.pow
    rw [hMsplit]
    exact ⟨(2:ℕ)^(s-1)-1, by omega⟩
  have hodd₂ : Odd (q*2^μ+1) := by
    have hd : 2 ∣ q*2^μ := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) q
    rcases hd with ⟨v,hv⟩
    exact ⟨v, by omega⟩
  have hhpow : M^(k-1) = (2:ℕ)^(s*(k-1)) := (pow_mul _ _ _).symm
  obtain ⟨hμeq, heq⟩ := odd_dyadic_cross hodd₁ hodd₂ (hhpow ▸ hcast)
  rw [hμeq, ← hhpow] at heq
  have hsquare : (M:ℤ)^2 ∣ (M:ℤ)^(k-1) := pow_dvd_pow _ (by omega)
  have heqZ : ((M:ℤ)-1)^k = (q:ℤ)*(M:ℤ)^(k-1)+1 := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ M)]
    exact_mod_cast heq
  apply phase_square_obstruction (M := (M:ℤ)) (by exact_mod_cast hM) hk
    (by exact_mod_cast (show k < M from hkM))
  rw [heqZ, add_sub_cancel_right]
  exact dvd_mul_of_dvd_right hsquare _

open Lean in
run_cmd do
  for name in #[``phase_exponent_window, ``square_dvd_one_sub_pow_error, ``phase_square_obstruction,
      ``phase_excludes_doubled_bias] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
