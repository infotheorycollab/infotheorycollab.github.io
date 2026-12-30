import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPairLocal

/-! Averaging the two endpoint half contributions over the cut phase. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

def pairAtOffset (n k a : ℕ) :=
  localPair n a ((a+k)%(n+1)) ((a+k)/(n+1))

lemma short_offset (n k a : ℕ) (_hk : 0 < k) (hkn : k < n+1) (ha : a < n+1) :
    pairAtOffset n k a =
      (if a < n+1-k then (-1:ℝ)^k else 0) -
      (if a = 0 then (-1:ℝ)^k/2 else 0) +
      (if a = n+1-k then (-1:ℝ)^k/2 else 0) := by
  unfold pairAtOffset localPair
  by_cases h : a+k < n+1
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    have e : a < n+1-k := by omega
    by_cases hz : a = 0
    · subst a
      simp [e,e.ne]; ring
    have hp : (-1:ℝ)^a * (-1:ℝ)^a = 1 := by
      rw [← mul_pow]
      norm_num
    simp [e,e.ne,hz,pow_add,← mul_assoc,hp]
  have hz : a ≠ 0 := by omega
  have he : a+k = (a+k-(n+1))+(n+1) := by omega
  have hl : a+k-(n+1) < n+1 := by omega
  rw [he, Nat.add_mod_right,Nat.add_div_right _ (Nat.succ_pos n),
    Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl]
  by_cases heq : a = n+1-k
  · have hk' : n+1 = a+k := by omega
    have hp : (-1:ℝ)^a * (-1:ℝ)^a = 1 := by
      rw [← mul_pow]
      norm_num
    have hpow : -((-1:ℝ)^n * (-1:ℝ)^a) = (-1:ℝ)^k := by
      calc
        _ = (-1:ℝ)^(n+1) * (-1:ℝ)^a := by rw [pow_succ]; ring
        _ = _ := by rw [hk',pow_add,mul_right_comm,hp,one_mul]
    simp only [zero_add,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_true,
      ite_eq_right hz,ite_eq_right (show ¬ a < n+1-k by omega),ite_eq_left heq,
      ite_eq_left (show a+k-(n+1) = 0 by omega),hpow]
    ring
  simp [hz,heq,show a+k-(n+1) ≠ 0 by omega,show ¬ a < n+1-k by omega]

lemma short_phase_sum (n k : ℕ) (hk : 0 < k) (hkn : k < n+1) :
    ∑ a : Fin (n+1), pairAtOffset n k a.val =
      ((n:ℝ)+1-k) * (-1:ℝ)^k := by
  rw [Fin.sum_univ_eq_sum_range (pairAtOffset n k) (n+1)]
  rw [sum_congr rfl (fun a ha => short_offset n k a hk hkn (mem_range.mp ha)),
    sum_add_distrib,sum_sub_distrib,← sum_filter]
  have he : (range (n+1)).filter (fun a => a < n+1-k) = range (n+1-k) := by
    ext a
    simp only [mem_filter,mem_range]
    omega
  rw [he,sum_const, card_range, nsmul_eq_mul,Nat.cast_sub (by omega : k ≤ n+1),
    Nat.cast_succ]
  simp [sum_ite_eq',mem_range,show n+1-k < n+1 by omega]

lemma long_offset (n k a : ℕ) (hk : n+1 ≤ k) (ha : a < n+1) :
    pairAtOffset n k a =
      if a = 0 ∧ n+1 ∣ k then
        if k = n+1 then (1-(-1:ℝ)^n)/4 else 1/4
      else 0 := by
  have hq : (a+k)/(n+1) ≠ 0 := by
    have h1 : 1 ≤ (a+k)/(n+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by omega)
    omega
  have he : (a+k)%(n+1) = 0 → (a+k)/(n+1) = 1 → a+k = n+1 := by
    intro hm hd
    have h := Nat.mod_add_div (a+k) (n+1)
    rw [hm,hd] at h
    omega
  unfold pairAtOffset localPair
  rw [ite_eq_right hq]
  by_cases hm : (a+k)%(n+1) = 0
  · rw [ite_eq_left hm]
    by_cases hd : (a+k)/(n+1) = 1
    · have ht := he hm hd
      have hz : a = 0 := by omega
      have h' : k = n+1 := by omega
      rw [ite_eq_left hd,ite_eq_left hz]
      simp [hz,h']
    rw [ite_eq_right hd]
    by_cases hz : a = 0
    · subst a
      simp only [zero_add] at hd hm
      have hn : k ≠ n+1 := by
        intro h
        subst k
        exact hd (Nat.div_self (Nat.succ_pos n))
      simp [Nat.dvd_of_mod_eq_zero hm,hn]
    simp [hz]
  rw [ite_eq_right hm]
  have hn : ¬(a = 0 ∧ n+1 ∣ k) := by
    rintro ⟨rfl,h⟩
    exact hm (by simpa using Nat.mod_eq_zero_of_dvd h)
  simp [hn]

lemma long_phase_sum (n k : ℕ) (hk : n+1 ≤ k) :
    ∑ a : Fin (n+1), pairAtOffset n k a.val =
      if n+1 ∣ k then
        if k = n+1 then (1-(-1:ℝ)^n)/4 else 1/4
      else 0 := by
  rw [sum_eq_single (0 : Fin (n+1))]
  · simp [long_offset n k 0 hk (Nat.succ_pos n)]
  · intro a _ ha
    have hz : a.val ≠ 0 := fun h => ha (Fin.ext h)
    rw [long_offset n k a.val hk a.isLt]
    simp [hz]
  · simp

end
run_cmd do
  for result in #[``short_offset, ``short_phase_sum, ``long_offset, ``long_phase_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
