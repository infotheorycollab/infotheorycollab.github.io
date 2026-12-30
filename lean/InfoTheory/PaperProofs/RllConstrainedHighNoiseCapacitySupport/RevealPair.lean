import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealEnergy
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ParityGap

/-! Pointwise BEC costs for masks of size zero, one or two. Short
pairs use conditioning on parity instead of an entropy modulus. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

def oneCost (n : ℕ) := 1/(8*((n:ℝ)+1)^2) + 1/(16*((n:ℝ)+1)^4)

lemma cell_sign_eval (n : ℕ) (i : Fin T) :
    av (cellLaw n T) (fun x => spin (x i)) = 1/(2*((n:ℝ)+1)) := by
  simpa [bitAt] using cell_single n T i.val i.isLt

lemma reveal_empty (P : ProbDist (Words T)) (m : Words T) (hm : keptMask m = ∅) :
    revealCost P m ≤ 0 := by
  refine (kept_kl_le P m).trans_eq ?_
  simp [hm,walshWeight,centeredCoef]

lemma reveal_single (n : ℕ) (m : Words T) (i : Fin T) (hm : keptMask m = {i}) :
    revealCost (cellLaw n T) m ≤ oneCost n := by
  have hi : m i = true := (mem_filter.mp (show i ∈ keptMask m by simp [hm])).2
  let read := fun x : Kept m → Bool => x ⟨i,hi⟩
  have he := shannonEntropy_map_le read ((cellLaw n T).map (retain m))
  rw [map_comp_eq] at he
  have hs := cell_sign_eval n i
  rw [av_sign] at hs
  have h := deficit_quartic (by positivity : (0:ℝ) ≤ 1/(2*(n+1)))
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [← hs,(bool_deficit _).1,hs] at h
  have he' : shannonEntropy ((cellLaw n T).map (fun x => x i)) ≤
      shannonEntropy ((cellLaw n T).map (retain m)) := he
  unfold revealCost oneCost
  rw [uniform_word_KL,← kept_card,hm,card_singleton,Nat.cast_one]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h' : (1/(2*((n:ℝ)+1)))^2/2+(1/(2*((n:ℝ)+1)))^4 = oneCost n := by
    unfold oneCost
    field_simp
    ring
  unfold oneCost at h'
  linarith only [h,h',mul_le_mul_of_nonneg_left he' hl.le]

lemma reveal_pair_short (n : ℕ) (m : Words T) (i j : Fin T) (hij : i < j)
    (hm : keptMask m = {i,j}) (hk : j.val-i.val < n+1) :
    revealCost (cellLaw n T) m ≤
      deficit (1-((j.val-i.val:ℕ):ℝ)/(n+1)) + 1/(2*((n:ℝ)+1)) := by
  have hi : m i = true := (mem_filter.mp (show i ∈ keptMask m by simp [hm])).2
  have hj : m j = true := (mem_filter.mp (show j ∈ keptMask m by simp [hm])).2
  let read := fun x : Kept m → Bool => (x ⟨i,hi⟩ ^^ x ⟨j,hj⟩,x ⟨i,hi⟩)
  have he := shannonEntropy_map_le read ((cellLaw n T).map (retain m))
  rw [map_comp_eq] at he
  have hb := pair_parity_bound (cellLaw n T) (fun x => x i) (fun x => x j)
    (by positivity : (0:ℝ) ≤ 1/(2*(n+1))) (cell_sign_eval n i) (cell_sign_eval n j)
  have ht := Nat.add_sub_of_le (Fin.le_def.mp hij.le)
  have hx := cell_pair_short n T i.val (j.val-i.val) (Nat.sub_pos_of_lt hij)
    (ht.trans_lt j.isLt) hk
  have hy : av (cellLaw n T) (fun x => spin (x i)*spin (x j)) =
      (-1:ℝ)^(j.val-i.val)*(1-((j.val-i.val:ℕ):ℝ)/(n+1)) := by
    unfold pairSpin at hx
    simpa [bitAt,ht] using hx
  rw [hy,deficit_phase] at hb
  apply le_trans _ hb
  unfold revealCost
  rw [uniform_word_KL,← kept_card,hm,card_pair hij.ne,Nat.cast_ofNat]
  change _ ≤ 2*Real.log 2 - Real.log 2 * shannonEntropy
    ((cellLaw n T).map (read ∘ retain m))
  linarith only [mul_le_mul_of_nonneg_left he (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

lemma reveal_pair_long (n : ℕ) (m : Words T) (i j : Fin T) (hij : i < j)
    (hm : keptMask m = {i,j}) (hk : n+1 ≤ j.val-i.val) :
    revealCost (cellLaw n T) m ≤ 1/((n:ℝ)+1)^2 := by
  let P := cellLaw n T
  let d := 1/(2*((n:ℝ)+1))
  have h0 : centeredCoef P ∅ = 0 := by simp [centeredCoef]
  have h1 (a : Fin T) : centeredCoef P {a} = d := by
    simp only [centeredCoef,singleton_ne_empty,ite_false]
    unfold walshCoef cellCharacter
    simpa [P,d] using cell_sign_eval n a
  have h2 : |centeredCoef P {i,j}| ≤ d := by
    rw [centeredCoef,ite_eq_right (insert_ne_empty i {j})]
    change |cellMoment n {i,j}| ≤ d
    rw [cellMoment_two n i j hij]
    exact cell_pair_bound n T i.val (j.val-i.val)
      ((Nat.add_sub_of_le (Fin.le_def.mp hij.le)).trans_lt j.isLt) hk
  refine (kept_kl_le P m).trans ?_
  rw [hm,walshWeight_insert (notMem_singleton.mpr hij.ne)]
  have e (w : Finset (Fin T) → ℝ) :
      walshWeight {j} w 1 = (w ∅)^2 + (w {j})^2 := by
    change walshWeight (insert j ∅) w 1 = _
    rw [walshWeight_insert (notMem_empty j)]
    simp [walshWeight]
  rw [e,e]
  simp only [Function.comp_apply,Finset.insert_empty,h0,h1,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,one_mul]
  have hh : (centeredCoef P {i,j})^2 ≤ d^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h2 2
  have he : 4*d^2 = 1/((n:ℝ)+1)^2 := by unfold d; field_simp; norm_num
  linarith only [hh,he,sq_nonneg d]

end
run_cmd do
  for result in #[``cell_sign_eval, ``reveal_empty, ``reveal_single,
      ``reveal_pair_short, ``reveal_pair_long] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
