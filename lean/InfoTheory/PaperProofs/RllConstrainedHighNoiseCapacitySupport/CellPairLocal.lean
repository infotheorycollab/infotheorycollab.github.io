import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellSeeds

/-! Conditional pair moments at a fixed phase. The adjacent-cell and
same-cell cases account for the two half contributions at the endpoints. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

lemma cellZ_same (n a b : ℕ) (hb : b ≠ 0) (i j : Fin T) (hij : i ≠ j) :
    av (iidDist fairSeed T) (fun x => cellZ n a (x i) (x j) * cellZ n b (x i) (x j)) =
      if a = 0 then (-1:ℝ)^b / 2 else (-1:ℝ)^a * (-1:ℝ)^b := by
  rw [fair_two i j hij (fun u v => cellZ n a u v * cellZ n b u v)]
  by_cases ha : a = 0
  · subst a
    simp only [cellZ,cell_start_sign,cell_inside_sign n b hb]
    norm_num [spin]; ring
  simp only [cellZ,cell_inside_sign n a ha,cell_inside_sign n b hb,ite_eq_right ha]
  norm_num [spin]; ring

lemma cellZ_adjacent (n a b : ℕ) (i j l : Fin T) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    av (iidDist fairSeed T) (fun x => cellZ n a (x i) (x j) * cellZ n b (x j) (x l)) =
      if b = 0 then
        if a = 0 then (1 - (-1:ℝ)^n) / 4 else -((-1:ℝ)^n * (-1:ℝ)^a) / 2
      else 0 := by
  let g := fun u v => cellZ n a u v * (if b = 0 then 1 - (-1:ℝ)^n * spin v else 0) / 2
  trans av (iidDist fairSeed T) (fun x => g (x i) (x j))
  · apply fair_flip l
    intro x
    simp only [flipSeed,ite_eq_right hil,ite_eq_right hjl,ite_true]
    rw [← mul_add,cellZ_right]
    unfold g
    ring
  rw [fair_two i j hij g]
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · subst a
      simp only [g,cellZ,cell_start_sign,ite_eq_left hb]
      norm_num [spin]; ring
    simp only [g,cellZ,cell_inside_sign n a ha,ite_eq_left hb,ite_eq_right ha]
    norm_num [spin]; ring
  simp [g,hb]

def localPair (n a b q : ℕ) : ℝ :=
  if q = 0 then
    if a = 0 then (-1:ℝ)^b / 2 else (-1:ℝ)^a * (-1:ℝ)^b
  else if b = 0 then
    if q = 1 then
      if a = 0 then (1 - (-1:ℝ)^n) / 4 else -((-1:ℝ)^n * (-1:ℝ)^a) / 2
    else if a = 0 then 1/4 else 0
  else 0

lemma cellZ_pair (n a b : ℕ) (j k : Fin T) (hj : j.val = 0)
    (hb : k.val = 0 → b ≠ 0) :
    av (iidDist fairSeed (T+1)) (fun x =>
      cellZ n a (x j.castSucc) (x j.succ) * cellZ n b (x k.castSucc) (x k.succ)) =
      localPair n a b k.val := by
  have h0 : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  by_cases h : k.val = 0
  · have hk : k = j := Fin.ext (h.trans hj.symm)
    subst k
    rw [cellZ_same n a b (hb h) _ _ h0]
    simp [localPair,hj]
  have h1 : j.castSucc ≠ k.succ := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castSucc,Fin.val_succ] at hv
    omega
  have h2 : j.succ ≠ k.succ := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ] at hv
    omega
  by_cases hk : k.val = 1
  · have he : k.castSucc = j.succ := Fin.ext (by simp [hk,hj])
    rw [he,cellZ_adjacent _ _ _ _ _ _ h0 h1 h2]
    simp [localPair,hk]
  have h3 : j.castSucc ≠ k.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castSucc] at hv
    omega
  have h4 : j.succ ≠ k.castSucc := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castSucc,Fin.val_succ] at hv
    omega
  rw [cellZ_disjoint n b k.castSucc k.succ (by simp [Fin.ext_iff])
    (fun x => cellZ n a (x j.castSucc) (x j.succ))
    (fun x => by simp [flipSeed,h3,h4]) (fun x => by simp [flipSeed,h1,h2]),
    cellZ_mean _ _ _ _ h0]
  by_cases ha : a = 0 <;> by_cases hb' : b = 0 <;> norm_num [localPair,h,hk,ha,hb']

end
run_cmd do
  for result in #[``cellZ_same, ``cellZ_adjacent, ``cellZ_pair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
