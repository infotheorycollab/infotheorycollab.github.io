import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedTransfer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageTV

/-! Exact innocent padding of the permutation-key shell code. -/

open InfoTheory InfoTheory.Bridge Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

private theorem pad_average_error [DecidableEq Y] (B : DMC Bool Y) {n m : ℕ}
    (hm : 0 < m) (p : ℕ) (enc : Fin m → Fin n → Bool) (dec : (Fin n → Y) → Fin m) :
    dmcAvgError B n (m+p) (padInnocent p enc) (fun y => Fin.castAdd p (dec y)) =
      ((m : ℝ)/(m+p : ℕ)) * dmcAvgError B n m enc dec + (p : ℝ)/(m+p : ℕ) := by
  have hmn : m + p ≠ 0 := by omega
  have hr : (0 : ℝ) < (m+p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hmn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold dmcAvgError
  rw [ite_eq_right hmn, ite_eq_right hm.ne', Fin.sum_univ_add]
  have hd (y : Fin n → Y) (j : Fin p) : Fin.castAdd p (dec y) ≠ Fin.natAdd m j := by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    omega
  simp only [padInnocent, Fin.addCases_left, Fin.addCases_right, Fin.castAdd_inj, hd, ne_eq,
    not_false_eq_true, ite_true]
  simp_rw [(B.power n).sum_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hm'.ne', hr.ne']

/-- Padding a keyed code has the exact two-component output law. -/
theorem keyed_padded_warden_law (W : DMC Bool Z) {n m K : ℕ}
    (hm : 0 < m) (hK : 0 < K) (p : ℕ) (enc : Fin K → Fin m → Fin n → Bool)
    (z : Fin n → Z) :
    let α := (m : ℝ)/(m+p : ℕ)
    keyedWardenLaw W (fun k => padInnocent p (enc k)) z =
      α * keyedWardenLaw W enc z + (1-α) * innocentWardenLaw W n z := by
  let α := (m : ℝ)/(m+p : ℕ)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmp : (0 : ℝ) < (m+p : ℕ) := by exact_mod_cast (show 0 < m+p by omega)
  have he (k : Fin K) : keylessWardenLaw W (padInnocent p (enc k)) z =
      α * keylessWardenLaw W (enc k) z + (1-α) * innocentWardenLaw W n z := by
    unfold keylessWardenLaw innocentWardenLaw α
    rw [Fin.sum_univ_add]
    simp [padInnocent]
    field_simp [hm'.ne', hmp.ne']
    <;> ring
  change _ = α * _ + (1-α) * _
  unfold keyedWardenLaw
  simp_rw [he, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK'.ne']
  <;> ring

/-- The printed floor padding yields at least the target active fraction,
with an error smaller than one message's fractional contribution. -/
theorem rounded_pad_fraction {m : ℕ} (hm : 0 < m) {μ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) :
    let p := ⌊(m : ℝ) * (1-μ) / μ⌋₊
    let α := (m : ℝ)/(m+p : ℕ)
    μ ≤ α ∧ α - μ < μ / (m+p : ℕ) := by
  let x := (m : ℝ) * (1-μ) / μ
  let p := ⌊x⌋₊
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hμ₁)) hμ₀.le
  have hp := Nat.floor_le hx
  have hlt := Nat.lt_floor_add_one x
  have hmp : (0 : ℝ) < (m+p : ℕ) := by exact_mod_cast (show 0 < m+p by omega)
  have he : μ*x = m*(1-μ) := by dsimp [x]; field_simp
  change μ ≤ (m:ℝ)/(m+p : ℕ) ∧ (m : ℝ)/(m+p : ℕ) - μ < μ / (m+p : ℕ)
  constructor
  · apply (le_div_iff₀ hmp).mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hp hμ₀.le, he]
  · have hs : (m : ℝ)/(m+p : ℕ) - μ = ((m : ℝ) - μ*(m+p : ℕ))/(m+p : ℕ) := by
      rw [sub_div, mul_div_cancel_right₀ μ hmp.ne']
    rw [hs]
    apply (div_lt_div_iff_of_pos_right hmp).mpr
    push_cast
    nlinarith only [mul_lt_mul_of_pos_left hlt hμ₀, he]

/-- The permutation-key shell code admits the printed innocent padding,
with its finite average error and exact warden mixture both identified. -/
theorem padded_shell_code [DecidableEq Y] (B : DMC Bool Y) (W : DMC Bool Z)
    {n w M : ℕ} (hw : w ≤ n) {X : Fin M → ShellWord n w} {ε μ : ℝ}
    (hX : MLGood B ε X) (hε : ε ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) :
    ∃ (m p K : ℕ) (enc : Fin K → Fin (m+p) → Fin n → Bool)
      (dec : Fin K → (Fin n → Y) → Fin (m+p)),
      0 < m ∧ 0 < K ∧ (M : ℝ) - Real.sqrt M ≤ m ∧ m ≤ M ∧
      p = ⌊(m : ℝ)*(1-μ)/μ⌋₊ ∧
      μ ≤ (m : ℝ)/(m+p : ℕ) ∧ (m : ℝ)/(m+p : ℕ) - μ < μ/(m+p : ℕ) ∧
      (∑ k, dmcAvgError B n (m+p) (enc k) (dec k)) / K ≤ 1 - μ*(1-ε) ∧
      ∀ z, keyedWardenLaw W enc z =
        ((m : ℝ)/(m+p : ℕ)) * (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf z +
          (1-(m : ℝ)/(m+p : ℕ)) * innocentWardenLaw W n z := by
  let F := binaryShell (dmcRow W false) (dmcRow W true) hw
  obtain ⟨m, hmlo, hmhi, hm, K, hK, enc, dec, herr, hF⟩ :=
    keyedMeasure_of_shell B W (fun S => S = F) hw hX rfl
  let p := ⌊(m : ℝ)*(1-μ)/μ⌋₊
  let α := (m : ℝ)/(m+p : ℕ)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmp : (0 : ℝ) < (m+p : ℕ) := by exact_mod_cast (show 0 < m+p by omega)
  obtain ⟨hfrac,hδ⟩ := rounded_pad_fraction hm hμ₀ hμ₁
  refine ⟨m,p,K,(fun k => padInnocent p (enc k)),(fun k y => Fin.castAdd p (dec k y)),
    hm,hK,hmlo,hmhi,rfl,hfrac,hδ,?_,?_⟩
  · have hbase (k : Fin K) : dmcAvgError B n m (enc k) (dec k) ≤ ε := by
      unfold dmcAvgError
      rw [if_neg hm.ne']
      apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => herr k j))
        (by positivity : 0 ≤ (1 / (m : ℝ)))).trans
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      exact le_rfl
    have he : (p : ℝ)/(m+p : ℕ) = 1 - α := by
      unfold α
      field_simp <;> push_cast <;> ring
    have ha (k : Fin K) :
        dmcAvgError B n (m+p) (padInnocent p (enc k)) (fun y => Fin.castAdd p (dec k y)) ≤
          1 - μ*(1-ε) := by
      rw [pad_average_error B hm, he]
      change α * dmcAvgError B n m (enc k) (dec k) + (1-α) ≤ _
      have hw₀ : 0 ≤ α := by unfold α; positivity
      linarith only [mul_le_mul_of_nonneg_left (hbase k) hw₀,
        mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hε)]
    apply (div_le_iff₀ hK').mpr
    calc
      _ ≤ ∑ k : Fin K, (1-μ*(1-ε)) := sum_le_sum fun k _ => ha k
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  · intro z
    have law := congrArg (fun S : ProbDist (Fin n → Z) => S.pmf z) hF
    have he := congrFun (codebookWardenLaw_uniform_eq_keyed hm hK W enc) z
    rw [keyed_padded_warden_law W hm hK, ← he, law]

open Lean in
run_cmd do
  for result in #[``keyed_padded_warden_law, ``rounded_pad_fraction, ``padded_shell_code] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
