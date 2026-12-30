import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdInnerDecision

/-! Connect real radius estimates to the integer cutoff of the scaled GMD algorithm. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Rounding the certified inner distance upward preserves the decoding guarantee. -/
theorem scaledGmdDecode_of_real_inner_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g erasures radius : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) {distance : ℝ}
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → distance ≤ hammingWt (innerEncode G a))
    (hZeros : n - hammingWt α ≤ erasures)
    (hRadius : 2 * (radius : ℝ) < distance * ((n - (K + g - 1) - erasures : ℕ) : ℝ))
    (received : Fin n × Fin m → ZMod 2) (sent : C.code)
    (hClose : hammingDist (flatScaledEncoder iso G C α sent) received ≤ radius)
    (outerDecode : (Fin n → Option F) → Option C.code)
    (hOuter : ∀ z : Fin n → Option F,
      (∑ i : Fin n, match z i with | none => 1 | some a => if a ≠ sent.val i then 2 else 0) <
        n - (K + g - 1) → outerDecode z = some sent) :
    scaledGmdDecode iso G C α ⌈distance⌉₊ radius received outerDecode = some sent := by
  have hRadius' : 2 * radius < ⌈distance⌉₊ * (n - (K + g - 1) - erasures) := by
    exact_mod_cast hRadius.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil distance) (Nat.cast_nonneg _))
  exact scaledGmdDecode_recovers iso G C α (fun a ha => Nat.ceil_le.mpr (hInner a ha))
    hZeros hRadius' received sent hClose outerDecode hOuter

/-- The quarter-length asymptotic lower bound gives the finite integer GMD cutoff. -/
theorem lowRate_gmd_integer_cutoff
    {m n pole erased radius : ℕ} {x r Cr Ce Cp : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hCutoff : pole + erased ≤ n)
    (hCr : 0 ≤ Cr) (hRate : r ≤ Cr * x)
    (hPole : (pole : ℝ) / n ≤ Cp * Real.sqrt x)
    (hErase : (erased : ℝ) / n ≤ Ce * Real.sqrt x)
    (hRadius : (radius : ℝ) / ((n : ℝ) * (m : ℝ)) <
      1 / 4 - (Real.sqrt Cr / 2 + (Ce + Cp) / 4) * Real.sqrt x) :
    2 * (radius : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r) * ((n - pole - erased : ℕ) : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : pole ≤ n := by omega
  have hE : erased ≤ n - pole := by omega
  have hScale := lowRate_halfDistance_ge hCr hRate
    (show 0 ≤ (erased : ℝ) / n by positivity) (show 0 ≤ (pole : ℝ) / n by positivity) hErase hPole
  have hNorm : (1 / 2 - Real.sqrt r) * (1 - (pole : ℝ) / n - (erased : ℝ) / n) / 2 =
      (m : ℝ) * (1 / 2 - Real.sqrt r) * ((n - pole - erased : ℕ) : ℝ) /
        (2 * ((n : ℝ) * (m : ℝ))) := by
    rw [Nat.cast_sub hE, Nat.cast_sub hμ]
    field_simp [hnR.ne', hmR.ne'] <;> ring
  rw [hNorm] at hScale
  have hPos : 0 < (n : ℝ) * (m : ℝ) := mul_pos hnR hmR
  apply (div_lt_div_iff_of_pos_right (show 0 < 2 * ((n : ℝ) * (m : ℝ)) by positivity)).mp
  calc
    _ = (radius : ℝ) / ((n : ℝ) * (m : ℝ)) := by field_simp [hPos.ne']
    _ < _ := hRadius.trans_le hScale

/-- At constant distance, a bound on the normalized pole degree translates directly
to the decoder cutoff with no multiplier erasures. -/
theorem constDelta_gmd_integer_cutoff
    {m n pole radius : ℕ} {distance bound : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hμ : pole ≤ n) (hd : 0 ≤ distance)
    (hPole : (pole : ℝ) / n ≤ bound)
    (hRadius : (radius : ℝ) / ((n : ℝ) * (m : ℝ)) < (1 - bound) * distance / 2) :
    2 * (radius : ℝ) < (m : ℝ) * distance * ((n - pole : ℕ) : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hScale : (1 - bound) * distance / 2 ≤ (1 - (pole : ℝ) / n) * distance / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hPole 1) hd) (by norm_num)
  have hNorm : (1 - (pole : ℝ) / n) * distance / 2 =
      (m : ℝ) * distance * ((n - pole : ℕ) : ℝ) / (2 * ((n : ℝ) * (m : ℝ))) := by
    rw [Nat.cast_sub hμ]
    field_simp [hnR.ne', hmR.ne'] <;> ring
  rw [hNorm] at hScale
  have hPos : 0 < (n : ℝ) * (m : ℝ) := mul_pos hnR hmR
  apply (div_lt_div_iff_of_pos_right (show 0 < 2 * ((n : ℝ) * (m : ℝ)) by positivity)).mp
  calc
    _ = (radius : ℝ) / ((n : ℝ) * (m : ℝ)) := by field_simp [hPos.ne']
    _ < _ := hRadius.trans_le hScale

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``scaledGmdDecode_of_real_inner_bound, ``lowRate_gmd_integer_cutoff,
      ``constDelta_gmd_integer_cutoff] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
