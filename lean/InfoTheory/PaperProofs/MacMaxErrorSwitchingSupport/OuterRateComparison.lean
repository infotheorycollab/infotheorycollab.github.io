import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.Basic
import Mathlib.Computability.Primrec.Basic

/-! Exact integer comparison for the strictly positive outer-rate certificates. -/

open InfoTheory

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-- Compare `b/c` with the outer rate at flip fraction `a/d` using integer powers. -/
def outerRateCheck (M a d b c : ℕ) : Bool :=
  decide (1 < M ∧
    2 ^ (b * d) * d ^ (d * c) * (M - 1) ^ (a * c) <
      M ^ (d * c) * a ^ (a * c) * (d - a) ^ ((d - a) * c))

theorem outerRateCheck_primrec :
    Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => outerRateCheck x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let D := ℕ × ℕ × ℕ × ℕ × ℕ
  have m : Primrec (fun x : D => x.1) := Primrec.fst
  have a : Primrec (fun x : D => x.2.1) := Primrec.fst.comp Primrec.snd
  have d : Primrec (fun x : D => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have b : Primrec (fun x : D => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have c : Primrec (fun x : D => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have dc := Primrec.nat_mul.comp d c
  have ac := Primrec.nat_mul.comp a c
  have bd := Primrec.nat_mul.comp b d
  have da := Primrec.nat_sub.comp d a
  have m1 := Primrec.nat_sub.comp m (Primrec.const 1)
  have left := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (pow.comp (Primrec.const 2) bd) (pow.comp d dc)) (pow.comp m1 ac)
  have right := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (pow.comp m dc) (pow.comp a ac))
    (pow.comp da (Primrec.nat_mul.comp da c))
  exact ((Primrec.nat_lt.comp (Primrec.const 1) m).and (Primrec.nat_lt.comp left right)).decide

/-- The finite certificate's transcendental strict bound can be checked by natural
arithmetic, including equality with the threshold and the saturating zero branch. -/
theorem outerRateCheck_spec {M a d b c : ℕ} (ha : 0 < a) (had : a < d) (hc : 0 < c) :
    outerRateCheck M a d b c = true ↔ (b : ℝ) / c <
      (if M ≤ 1 then 0 else max (Real.logb 2 (M : ℝ) - binaryEntropy ((a : ℝ) / d) -
        ((a : ℝ) / d) * Real.logb 2 ((M - 1 : ℕ) : ℝ)) 0) := by
  by_cases hM : 1 < M
  · have hMle : ¬ M ≤ 1 := not_le.mpr hM
    have hm1 : 0 < M - 1 := Nat.sub_pos_of_lt hM
    have hda : 0 < d - a := Nat.sub_pos_of_lt had
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hdR : (0 : ℝ) < d := by exact_mod_cast ha.trans had
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    have hmR : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt hM)
    have hm1R : 0 < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hdaR : 0 < ((d - a : ℕ) : ℝ) := by exact_mod_cast hda
    have hcomplement : 1 - (a : ℝ) / d = ((d - a : ℕ) : ℝ) / d := by
      rw [Nat.cast_sub had.le]
      field_simp [hdR.ne'] <;> ring
    let L : ℝ := (2 : ℝ) ^ (b * d) * (d : ℝ) ^ (d * c) * ((M - 1 : ℕ) : ℝ) ^ (a * c)
    let R : ℝ := (M : ℝ) ^ (d * c) * (a : ℝ) ^ (a * c) * ((d - a : ℕ) : ℝ) ^ ((d - a) * c)
    have hL : 0 < L := by dsimp [L]; positivity
    have hR : 0 < R := by dsimp [R]; positivity
    have hlogL : Real.log L = (d : ℝ) * c * Real.log 2 *
        ((b : ℝ) / c + Real.logb 2 d + ((a : ℝ) / d) * Real.logb 2 ((M - 1 : ℕ) : ℝ)) := by
      dsimp only [L]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow, Nat.cast_mul, Real.logb]
      field_simp [hdR.ne', hcR.ne', (Real.log_pos one_lt_two).ne'] <;> ring
    have hlogR : Real.log R = (d : ℝ) * c * Real.log 2 *
        (Real.logb 2 M + ((a : ℝ) / d) * log2 ((a : ℝ) / d) +
          ((d - a : ℕ) : ℝ) / d * log2 (((d - a : ℕ) : ℝ) / d) + Real.logb 2 d) := by
      dsimp only [R]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow, Nat.cast_mul, Real.logb, log2]
      rw [Real.log_div haR.ne' hdR.ne', Real.log_div hdaR.ne' hdR.ne', Nat.cast_sub had.le]
      field_simp [hdR.ne', (Real.log_pos one_lt_two).ne'] <;> ring
    have hcheck : outerRateCheck M a d b c = true ↔ L < R := by
      simp only [outerRateCheck, decide_eq_true_eq, hM, true_and]
      dsimp only [L, R]
      constructor <;> intro h <;> exact_mod_cast h
    rw [hcheck, ← Real.log_lt_log_iff hL hR, hlogL, hlogR,
      mul_lt_mul_iff_of_pos_left (mul_pos (mul_pos hdR hcR) (Real.log_pos one_lt_two))]
    rw [if_neg hMle, lt_max_iff,
      or_iff_left (not_lt_of_ge (by positivity : 0 ≤ (b : ℝ) / c))]
    unfold binaryEntropy negPLogP
    rw [hcomplement, if_neg (not_le.mpr (div_pos haR hdR)),
      if_neg (not_le.mpr (div_pos hdaR hdR))]
    constructor <;> intro h <;> linarith
  · have hMle : M ≤ 1 := le_of_not_gt hM
    simp [outerRateCheck, hM, hMle, not_lt_of_ge (by positivity : 0 ≤ (b : ℝ) / c)]

run_cmd do
  for result in #[``outerRateCheck_primrec, ``outerRateCheck_spec] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
