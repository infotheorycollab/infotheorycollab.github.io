import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Circulant

/-! The two rational witnesses in the circulant channel's witness table. -/

open InfoTheory

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable

noncomputable section

def seed (a b c : ℝ) : Fin 4 → ℝ := ![a, b, c, b]

def input (a b c : ℝ) (x : Fin 4) : ℝ := seed a b c x ^ 4

def output (a b c : ℝ) (y : Fin 4) : ℝ :=
  ∑ x : Fin 4, Wcirc.trans x y * input a b c x

def normalizer (a b c : ℝ) : ℝ := (1 / 4 : ℝ) * ∑ y : Fin 4, output a b c y ^ 5

private theorem input_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : Fin 4) :
    0 < input a b c x := by
  apply pow_pos
  fin_cases x <;> simp [seed, ha, hb, hc]

private theorem output_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (y : Fin 4) :
    0 < output a b c y :=
  Finset.sum_pos (fun x _ => mul_pos (Wcirc_pos x y) (input_pos ha hb hc x)) Finset.univ_nonempty

private theorem normalizer_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < normalizer a b c :=
  mul_pos (by norm_num)
    (Finset.sum_pos (fun y _ => pow_pos (output_pos ha hb hc y) 5) Finset.univ_nonempty)

/-- The actual normalized joint tilt in the manuscript. -/
def tilt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ProbDist (Fin 4 × Fin 4) where
  pmf xy := (Wcirc.joint U4).pmf xy * input a b c xy.1 * output a b c xy.2 ^ 4 /
    normalizer a b c
  nonneg xy := (div_pos
    (mul_pos (mul_pos (mul_pos (U4_pos xy.1) (Wcirc_pos xy.1 xy.2))
      (input_pos ha hb hc xy.1)) (pow_pos (output_pos ha hb hc xy.2) 4))
    (normalizer_pos ha hb hc)).le
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp only [DMC.joint, U4]
    have hstep (y : Fin 4) :
        ∑ x : Fin 4, (1 / 4 : ℝ) * Wcirc.trans x y * input a b c x *
          output a b c y ^ 4 / normalizer a b c =
          ((1 / 4 : ℝ) * output a b c y ^ 5) / normalizer a b c := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hfactor :
          ∑ x : Fin 4, (1 / 4 : ℝ) * Wcirc.trans x y * input a b c x =
          (1 / 4 : ℝ) * output a b c y := by
        unfold output
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [hfactor]
      ring
    simp_rw [hstep, ← Finset.sum_div, ← Finset.mul_sum]
    exact div_self (normalizer_pos ha hb hc).ne'

/-- The printed Gibbs lower bound in bits before rounding. -/
def gibbsBound (a b c : ℝ) : ℝ :=
  Real.log (normalizer a b c / (((1 / 4 : ℝ) * ∑ x : Fin 4, seed a b c x ^ 5) ^ 4)) /
    (5 * Real.log 2)

/-- The difference between the two sides of Nair's inequality at the actual tilt, in bits. -/
def violation (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ℝ :=
  let Q := tilt a b c ha hb hc
  let P := Wcirc.joint U4
  (4 / 5 : ℝ) * (klDivergence Q.fst P.fst + klDivergence Q.snd P.snd) - klDivergence Q P

theorem seed_power (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : Fin 4) :
    input a b c x ^ (5 / 4 : ℝ) = seed a b c x ^ 5 := by
  have hx : 0 ≤ seed a b c x := by fin_cases x <;> simp [seed, ha.le, hb.le, hc.le]
  rw [input, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num


theorem gibbsBound_eq_log_norm_ratio {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    gibbsBound a b c =
      log2 ((normalizer a b c ^ (1 / 5 : ℝ)) /
        (((1 / 4 : ℝ) * ∑ x : Fin 4, input a b c x ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ))) := by
  simp_rw [seed_power a b c ha hb hc]
  let z := normalizer a b c
  let s : ℝ := (1 / 4 : ℝ) * ∑ x : Fin 4, seed a b c x ^ 5
  have hz : 0 < z := normalizer_pos ha hb hc
  have hs : 0 < s := mul_pos (by norm_num) (Finset.sum_pos (fun x _ => by
    apply pow_pos
    fin_cases x <;> simp [seed, ha, hb, hc]) Finset.univ_nonempty)
  change Real.log (z / s ^ (4 : ℕ)) / (5 * Real.log 2) =
    Real.log (z ^ (1 / 5 : ℝ) / s ^ (4 / 5 : ℝ)) / Real.log 2
  rw [Real.log_div hz.ne' (pow_pos hs 4).ne',
    Real.log_div (Real.rpow_pos_of_pos hz _).ne' (Real.rpow_pos_of_pos hs _).ne',
    Real.log_rpow hz, Real.log_rpow hs, Real.log_pow]
  ring

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable.tilt,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable.seed_power,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable.gibbsBound_eq_log_norm_ratio] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
