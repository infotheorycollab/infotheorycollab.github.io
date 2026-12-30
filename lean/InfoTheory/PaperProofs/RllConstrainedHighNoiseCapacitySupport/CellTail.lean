import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellCount

/-! Lemma 5(c) for the actual repaired cell law. The subset encodings
also work for windows shorter than a cell. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section
variable {n T : ℕ}

lemma cellMoment_abs (n : ℕ) (s : Finset (Fin T)) : |cellMoment n s| ≤ 1 := by
  unfold cellMoment av
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [← (cellLaw n T).sum_one]
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_of_nonneg ((cellLaw n T).nonneg x)]
  have he : |cellCharacter s x| = 1 := by
    unfold cellCharacter
    rw [Finset.abs_prod]
    apply prod_eq_one
    intro i _
    cases h : x i <;> norm_num [spin]
  rw [he,mul_one]

lemma cell_tail_close (n : ℕ) (A : Finset (Finset (Fin T)))
    (ha : ∀ s ∈ A, 3 ≤ s.card ∧ ¬ Spread (n+1) s)
    {x : ℝ} (hx : 0 ≤ x) (ht : T*x ≤ 1) :
    ∑ s ∈ A, x^s.card * (cellMoment n s)^2 ≤ 2*(T:ℝ)^2*(n+1)*x^3 := by
  have hb := count_close A ha hx ht
  rw [Nat.cast_succ] at hb
  refine le_trans (sum_le_sum ?_) hb
  intro s _
  have h : (cellMoment n s)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (cellMoment_abs n s) 2
  exact mul_le_of_le_one_right (by positivity) h

open scoped Classical in
lemma cell_tail_spread (n : ℕ) (A : Finset (Finset (Fin T)))
    (ha : ∀ s ∈ A, 3 ≤ s.card ∧ Spread (n+1) s)
    {x : ℝ} (hx : 0 ≤ x) (ht : T*x ≤ 1) :
    ∑ s ∈ A, x^s.card * (cellMoment n s)^2 ≤
      (T:ℝ)^3*x^3/(8*((n:ℝ)+1)^4) := by
  let B := A.filter (SameResidue (n+1))
  have hB : ∀ s ∈ B, 3 ≤ s.card ∧ SameResidue (n+1) s := by
    intro s hs
    obtain ⟨hm,hp⟩ := mem_filter.mp hs
    exact ⟨(ha s hm).1,hp⟩
  have hc := count_residue B (Nat.succ_pos n) hB hx ht
  rw [Nat.cast_succ] at hc
  calc
    _ = ((n:ℝ)+1)⁻¹^2 * ∑ s ∈ B, (x/4)^s.card := by
      unfold B
      rw [sum_filter,mul_sum]
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨hsize,hspread⟩ := ha s hs
      rw [spread_moment (card_pos.mp (by omega)) hspread]
      by_cases hr : SameResidue (n+1) s
      · simp only [ite_eq_left hr,mul_pow]
        have hp : ((1/2:ℝ)^s.card)^2 = (1/4:ℝ)^s.card := by
          rw [← pow_mul,mul_comm s.card,pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num]
        rw [hp,mul_left_comm,← mul_pow]
        ring
      simp [hr]
    _ ≤ ((n:ℝ)+1)⁻¹^2 * ((T:ℝ)^3*x^3/(8*((n:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by field_simp <;> ring

theorem cell_tail (n T : ℕ) {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t)
    (hct : c*T*t ≤ 1) :
    ∑ s : Finset (Fin T) with 3 ≤ s.card, (c*t)^s.card * (cellMoment n s)^2 ≤
      2*c^3*(T:ℝ)^2*(n+1)*t^3 + c^3*(T:ℝ)^3*t^3/(8*((n:ℝ)+1)^4) := by
  classical
  let A := (univ : Finset (Finset (Fin T))).filter (fun s => 3 ≤ s.card)
  have hx : 0 ≤ c*t := mul_nonneg (by linarith) ht
  have ht' : (T:ℝ)*(c*t) ≤ 1 := by linarith
  have h1 := cell_tail_close n (A.filter (fun s => ¬Spread (n+1) s))
    (fun s hs => ⟨(mem_filter.mp (mem_filter.mp hs).1).2,(mem_filter.mp hs).2⟩) hx ht'
  have h2 := cell_tail_spread n (A.filter (Spread (n+1)))
    (fun s hs => ⟨(mem_filter.mp (mem_filter.mp hs).1).2,(mem_filter.mp hs).2⟩) hx ht'
  have h := add_le_add h2 h1
  rw [sum_filter_add_sum_filter_not] at h
  exact h.trans_eq (by ring)

end
run_cmd do
  for result in #[``cellMoment_abs, ``cell_tail_close, ``cell_tail_spread, ``cell_tail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
