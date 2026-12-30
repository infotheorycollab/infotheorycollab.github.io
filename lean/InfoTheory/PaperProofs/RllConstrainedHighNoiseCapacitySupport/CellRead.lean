import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PaddedPhase

/-! Physical cell reader for the alternating construction of Section III.
The length is n+1. A cell's first raw bit is repaired only when both
raw bits across the cut are one. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def alternateBit (b : Bool) : ℕ → Bool
  | 0 => b
  | i+1 => !(alternateBit b i)

def repairBit (last first : Bool) := first && !last

def cellBit (n o : ℕ) (prev cur : Bool) :=
  if o = 0 then repairBit (alternateBit prev n) cur else alternateBit cur o

lemma alternate_spin (b : Bool) (o : ℕ) :
    spin (alternateBit b o) = (-1:ℝ)^o * spin b := by
  induction o with
  | zero => simp [alternateBit]
  | succ o ih =>
    rw [alternateBit, pow_succ, mul_right_comm, ← ih]
    cases alternateBit b o <;> norm_num [spin]

lemma repair_spin (u v : Bool) :
    spin (repairBit u v) = (1 + spin v - spin u + spin u * spin v) / 2 := by
  cases u <;> cases v <;> norm_num [spin,repairBit]

lemma cell_start_sign (n : ℕ) (prev cur : Bool) :
    spin (cellBit n 0 prev cur) =
      (1 + spin cur - (-1:ℝ)^n * spin prev + (-1:ℝ)^n * spin prev * spin cur) / 2 := by
  simp [cellBit, repair_spin, alternate_spin]

lemma cell_inside_sign (n o : ℕ) (ho : o ≠ 0) (prev cur : Bool) :
    spin (cellBit n o prev cur) = (-1:ℝ)^o * spin cur := by
  simp [cellBit,ho,alternate_spin]

lemma cell_cut_defects (n : ℕ) (hn : 0 < n) (a b c : Bool) :
    ((cellBit n n a b = false ∧ cellBit n 0 b c = false) ↔
      (alternateBit b n = false ∧ c = false)) ∧
    ((cellBit n 0 b c = false ∧ cellBit n 1 b c = false) ↔
      (alternateBit b n = true ∧ c = true)) := by
  simp only [cellBit, ite_eq_right hn.ne', ite_eq_right (by decide : (1:ℕ) ≠ 0),
    alternateBit, repairBit]
  cases alternateBit b n <;> cases c <;> simp

lemma cell_inside_step (n o : ℕ) (a b : Bool) :
    cellBit n o a b = true → cellBit n (o+1) a b = false := by
  by_cases ho : o = 0
  · subst o
    cases b <;> simp [cellBit, alternateBit, repairBit]
  simp [cellBit,ho,alternateBit]

lemma cell_cut_step (n : ℕ) (hn : 0 < n) (a b c : Bool) :
    cellBit n n a b = true → cellBit n 0 b c = false := by
  simp only [cellBit, ite_eq_right hn.ne']
  intro h
  simp [repairBit,h]

/-- θ is the offset into the cell at the left endpoint. Thus the
printed cut phase is its negative modulo n+1. Seed 0 is the preceding
cell, required for the repair even at the first observed coordinate. -/
def cellRead {n : ℕ} (θ : Fin (n+1)) (T : ℕ) (x : Words (T+1)) : Words T :=
  fun i => cellBit n ((θ.val+i.val)%(n+1))
    (x (paddedIndex θ i).castSucc) (x (paddedIndex θ i).succ)

lemma cellRead_legal {n : ℕ} (hn : 0 < n) (θ : Fin (n+1)) (T : ℕ)
    (x : Words (T+1)) (i : ℕ) (hi : i+1 < T) :
    bitAt i (cellRead θ T x) = true → bitAt (i+1) (cellRead θ T x) = false := by
  let a := θ.val+i
  let j : Fin T := ⟨i,by omega⟩
  let k : Fin T := ⟨i+1,hi⟩
  simp only [bitAt, dite_eq_left (show i < T by omega), dite_eq_left hi]
  change cellBit n (a%(n+1)) (x (paddedIndex θ j).castSucc) (x (paddedIndex θ j).succ) = true →
    cellBit n ((θ.val+(i+1))%(n+1)) (x (paddedIndex θ k).castSucc)
      (x (paddedIndex θ k).succ) = false
  have ha := Nat.mod_add_div a (n+1)
  have hm := Nat.mod_lt a (Nat.succ_pos n)
  by_cases h : a%(n+1) = n
  · have e : θ.val+(i+1) = (a/(n+1)+1)*(n+1) := by
      rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
      unfold a at *
      omega
    have he : (paddedIndex θ k).castSucc = (paddedIndex θ j).succ := by
      apply Fin.ext
      change (θ.val+(i+1))/(n+1) = a/(n+1)+1
      rw [e,Nat.mul_div_cancel _ (Nat.succ_pos n)]
    rw [he, h, e, Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)]
    exact cell_cut_step n hn _ _ _
  have e : θ.val+(i+1) = a%(n+1)+1 + (n+1)*(a/(n+1)) := by
    unfold a at *
    omega
  have hl : a%(n+1)+1 < n+1 := Nat.succ_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ hm) h)
  have he : paddedIndex θ k = paddedIndex θ j := by
    apply Fin.ext
    change (θ.val+(i+1))/(n+1) = a/(n+1)
    rw [e, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hl, zero_add]
  rw [he,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  exact cell_inside_step n _ _ _

end
run_cmd do
  for result in #[``alternate_spin, ``repair_spin, ``cell_start_sign, ``cell_inside_sign,
      ``cell_cut_defects, ``cell_inside_step, ``cell_cut_step, ``cellRead_legal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
