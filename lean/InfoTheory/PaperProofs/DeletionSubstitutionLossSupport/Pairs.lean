import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Forms

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Test := ℝ × ℝ → ℝ

variable {k : ℕ}

noncomputable def coeff (b : Test) (H m ρ : ℝ) (i d : Fin k) :=
  ρ^2 * b (((i.val:ℝ)+1)/H, ((d.val:ℝ)+1)/m)

noncomputable def forward (b : Test) (H m ρ : ℝ) (i j : Fin k) :=
  if i.val < j.val then ρ^2 * b (((i.val:ℝ)+1)/H, ((j.val:ℝ)-i.val)/m) else 0

noncomputable def pairForm (k : ℕ) (b : Test) (H m ρ : ℝ) : Form (Fin k) where
  c i j := forward b H m ρ i j + forward b H m ρ j i
  symm _ _ := add_comm _ _
  diag i := by simp [forward]

theorem pair_quad (b : Test) (H m ρ : ℝ) (x : Fin k → ℝ) :
    quad (pairForm k b H m ρ) x =
      ∑ i, ∑ j, forward b H m ρ i j * x i * x j := by
  let f (i j : Fin k) := forward b H m ρ i j * x i * x j
  have he (i j : Fin k) : x i * ((pairForm k b H m ρ).c i j * x j) = f i j + f j i := by
    unfold f pairForm
    simp only
    ring
  have ht : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  simp only [quad,dot,field,Finset.mul_sum,he,Finset.sum_add_distrib,ht]
  unfold f
  ring

theorem pair_energy (k : ℕ) (b : Test) (H m ρ : ℝ) :
    energy (pairForm k b H m ρ) / 2 =
      ∑ i : Fin k, ∑ j : Fin k, forward b H m ρ i j ^ 2 := by
  let f := fun i j : Fin k => forward b H m ρ i j ^ 2
  have he (i j : Fin k) : (pairForm k b H m ρ).c i j ^ 2 = f i j + f j i := by
    simp only [pairForm,f,forward]
    split_ifs <;> first | omega | ring
  have ht : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  simp only [energy,he,Finset.sum_add_distrib,ht]
  unfold f
  ring

theorem lag_sum (i : Fin k) (g : ℝ → ℝ) :
    (∑ j : Fin k, if i.val < j.val then g ((j.val:ℝ)-i.val) else 0) =
      ∑ d : Fin k, if i.val+d.val+1 < k then g ((d.val:ℝ)+1) else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun j hj => (⟨j.val-i.val-1,by omega⟩ : Fin k))
    (fun d hd => (⟨i.val+d.val+1,(Finset.mem_filter.mp hd).2⟩ : Fin k)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change i.val + (j.val-i.val-1)+1 < k; omega⟩
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change i.val < i.val+d.val+1; omega⟩
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    ext
    change i.val+(j.val-i.val-1)+1=j.val
    omega
  · intro d hd
    ext
    change i.val+d.val+1-i.val-1=d.val
    omega
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ j.val-i.val),Nat.cast_sub (by omega : i.val ≤ j.val)]
    push_cast
    ring

theorem lag_energy (k : ℕ) (b : Test) (H m ρ : ℝ) :
    energy (pairForm k b H m ρ) / 2 =
      ρ^4 * ∑ i : Fin k, ∑ d : Fin k, if i.val+d.val+1 < k then
        b (((i.val:ℝ)+1)/H,((d.val:ℝ)+1)/m)^2 else 0 := by
  rw [pair_energy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := lag_sum i (fun r => ρ^4 * b (((i.val:ℝ)+1)/H,r/m)^2)
  simp only [forward,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),mul_pow,← pow_mul,
    show 2*2=4 by norm_num,Finset.mul_sum,mul_ite,mul_zero]
  exact h

run_cmd do
  for result in #[``pair_quad, ``pair_energy, ``lag_sum, ``lag_energy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
