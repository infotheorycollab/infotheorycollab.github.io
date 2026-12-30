import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRead

/-! Exact mean sign of the marked source. Each interior cut contributes
one half in expectation. The marker and guards contribute four. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n L : ℕ}

lemma renewal_bit_mean (j : Fin (n+1)) (L o : ℕ) :
    av (iidDist fairSeed (n+1)) (fun x => spin (blockCell L x j o)) =
      if j.val ≠ 0 ∧ o = 0 then 1/2 else 0 := by
  by_cases hj : j.val = 0
  · simp only [blockCell,hj,↓reduceIte,ne_eq,not_true_eq_false,false_and,alternate_spin]
    rw [av_scale]
    have he : av (iidDist fairSeed (n+1)) (fun x => spin (x j)) = 0 := by
      rw [← av_const (iidDist fairSeed (n+1)) 0]
      apply fair_flip j
      intro x
      cases h : x j <;> simp [flipSeed,h,spin]
    rw [he,mul_zero]
  simp only [blockCell,hj,↓reduceIte,ne_eq,not_false_eq_true,true_and]
  exact cellZ_mean (L-1) o ⟨j.val-1,by omega⟩ j (fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega)

def dataMean (n L i : ℕ) :=
  av (iidDist fairSeed (n+1)) (fun x => spin (dataBit L x i))

lemma renewal_cell_sum (hL : 0 < L) (j : Fin (n+1)) {d : ℕ}
    (hd : 0 < d) (hu : d ≤ L ∨ j.val = n) :
    ∑ i ∈ range d, dataMean n L (j.val*L+i) = if j.val = 0 then 0 else 1/2 := by
  have he (i : ℕ) (hi : i < d) :
      dataMean n L (j.val*L+i) = if j.val ≠ 0 ∧ i = 0 then 1/2 else 0 := by
    unfold dataMean
    simp only [data_local hL _ j (show i < L ∨ j.val = n by omega),renewal_bit_mean]
  rw [sum_eq_single 0,he 0 hd]
  · by_cases hj : j.val = 0 <;> simp [hj]
  · exact fun i hi hn => by rw [he i (mem_range.mp hi),ite_eq_right (by simp [hn])]
  simp [hd]

lemma renewal_data_sum (hL : 0 < L) (n u : ℕ) :
    ∑ i ∈ range ((n+1)*L+u), dataMean n L i = (n:ℝ)/2 := by
  have aux (m : ℕ) (hm : m ≤ n) :
      ∑ i ∈ range (m*L), dataMean n L i =
        if m = 0 then 0 else (m:ℝ)/2-1/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,sum_range_add, ih (by omega),
        renewal_cell_sum hL (⟨m,by omega⟩ : Fin (n+1)) hL (.inl le_rfl)]
      by_cases hs : m = 0 <;> simp [hs] <;> ring
  have hlast := renewal_cell_sum hL (Fin.last n) (show 0 < L+u by omega) (.inr rfl)
  simp only [Fin.val_last] at hlast
  rw [Nat.succ_mul,add_assoc,sum_range_add,aux n le_rfl,hlast]
  by_cases hn : n = 0 <;> simp [hn]

lemma renewal_sign_sum (hL : 0 < L) (n : ℕ) (u : Fin (L+1)) :
    av (iidDist fairSeed (n+1)) (fun x =>
      ∑ i : Fin ((n+1)*L+u.val+7+1), spin (blockRead (u,x) i.val)) = (n:ℝ)/2+4 := by
  let D := (n+1)*L+u.val
  let f := fun i => av (iidDist fairSeed (n+1)) (fun x => spin (blockRead (u,x) i))
  rw [av_sum (iidDist fairSeed (n+1)) (fun (i : Fin ((n+1)*L+u.val+7+1)) x => spin (blockRead (u,x) i.val))]
  change ∑ i : Fin (D+7+1), f i.val = _
  rw [Fin.sum_univ_eq_sum_range f,show D+7+1 = 6+D+2 by omega,sum_range_add,sum_range_add]
  have hp (i : ℕ) (hi : i < 6) : f i = spin (decide (i = 4)) := by
    simp only [f,blockRead,hi,↓reduceIte,av_const]
  have hc : ∑ i ∈ range 6, f i = 4 := by
    rw [sum_congr rfl (fun i hi => hp i (mem_range.mp hi))]
    norm_num [sum_range_succ,spin]
  have hd (i : ℕ) (hi : i ∈ range D) : f (6+i) = dataMean n L i := by
    have hh : 6+i < (n+1)*L+u.val+6 := by have := mem_range.mp hi; unfold D at *; omega
    simp only [f,blockRead,show ¬ 6+i < 6 by omega,hh,↓reduceIte,Nat.add_sub_cancel_left,dataMean]
  have hs : ∑ i ∈ range 2, f (6+D+i) = 0 := by
    have h (i : ℕ) : f (6+D+i) = spin (decide (i = 1)) := by
      have h1 : ¬ 6+D+i < (n+1)*L+u.val+6 := by unfold D; omega
      have h2 : 6+D+i = (n+1)*L+u.val+7 ↔ i = 1 := by unfold D; omega
      simp only [f,blockRead,show ¬ 6+D+i < 6 by omega,h1,h2,↓reduceIte,av_const]
    norm_num [sum_range_succ,h,spin]
  rw [hc,hs,sum_congr rfl hd,renewal_data_sum hL n u.val]
  ring

theorem renewal_bias (hL : 0 < L) (n : ℕ) :
    (renewalBlocks n L).chain.source.bias =
      (((n:ℝ)+1+7)/2)/(((n:ℝ)+1+1/2)*L+8) := by
  rw [Blocks.bias,renewal_mean,renewal_average]
  congr 1
  rw [← av_const (ProbDist.uniform (α := Fin (L+1))) (((n:ℝ)+1+7)/2)]
  apply congrArg _
  funext u
  exact (renewal_sign_sum hL n u).trans (by ring)

end
run_cmd do
  for result in #[``renewal_bit_mean, ``renewal_cell_sum, ``renewal_data_sum, ``renewal_sign_sum,
      ``renewal_bias] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
