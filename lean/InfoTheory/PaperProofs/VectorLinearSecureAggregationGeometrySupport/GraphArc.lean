import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.GraphSelection

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
open ConicModel UniformInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}

lemma choose (b : Fin K → Bool) (hq : K*(K-1)+4 < Fintype.card F) :
    ∃ t : Fin K → F, (∀ i, t i^4-t i ≠ 0) ∧
      avoids (fun i => sample (b i) (t i)) ∧ Arc (fun i => sample (b i) (t i)) := by
  induction K with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at hq
    obtain ⟨u,hu,ha,hc⟩ := ih (fun i => b i.succ) (by
      exact lt_of_le_of_lt (by gcongr <;> omega) hq)
    let x (i : Fin k) := sample (b i.succ) (u i)
    have hx (i : Fin k) : x i 1 ≠ 0 ∨ x i 2 ≠ 0 := by
      cases h : b i.succ <;> simp [x,sample,h]
    obtain ⟨v,hv,hm,he⟩ := select (b 0) ha hx (by rw [mul_comm];exact hq)
    let y := sample (b 0) v
    refine ⟨Fin.cons v u,fun i => Fin.cases hv hu i,?_,?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp
      · rename_i j
        intro _ h
        apply hm j
        change minor y (x j) = 0 at h
        change minor (x j) y = 0
        unfold minor at *
        linear_combination -h
      · exact fun _ => hm _
      · exact fun h => ha _ _ (fun e => h (congrArg Fin.succ e))
    · intro i j l
      induction i using Fin.cases <;> induction j using Fin.cases <;> induction l using Fin.cases
      · simp
      · simp
      · simp
      · rename_i j l
        intro _ _ hjl hz
        apply he j l (fun e => hjl (congrArg Fin.succ e))
        change (columns y (x j) (x l)).det = 0 at hz
        change (columns (x j) (x l) y).det = 0
        simp [columns,Matrix.det_fin_three] at hz ⊢
        linear_combination hz
      · simp
      · rename_i i l
        intro _ hil _ hz
        apply he i l (fun e => hil (congrArg Fin.succ e))
        change (columns (x i) y (x l)).det = 0 at hz
        change (columns (x i) (x l) y).det = 0
        simp [columns,Matrix.det_fin_three] at hz ⊢
        linear_combination -hz
      · exact fun h _ _ => he _ _ (fun e => h (congrArg Fin.succ e))
      · exact fun a b c => hc _ _ _ (fun e => a (congrArg Fin.succ e))
          (fun e => b (congrArg Fin.succ e)) (fun e => c (congrArg Fin.succ e))

lemma spark {x : Fin K → Fin 3 → F} (ha : avoids x) (hc : Arc x) :
    FullSpark (Matrix.of x) ∧ FullSpark ((Matrix.of x).submatrix id Fin.succ) := by
  constructor
  · intro e u hu
    have hd := hc (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide))
    apply Matrix.eq_zero_of_mulVec_eq_zero (show (columns (x (e 0)) (x (e 1)) (x (e 2)))ᵀ.det ≠ 0
      from by rw [Matrix.det_transpose]; exact hd)
    ext i; fin_cases i
    · exact hu 0
    · exact hu 1
    · exact hu 2
  · intro e u hu
    apply Matrix.eq_zero_of_mulVec_eq_zero (show ((Matrix.of x).submatrix e Fin.succ).det ≠ 0
      from by rw [Matrix.det_fin_two]; exact ha _ _ (e.injective.ne (by decide)))
    exact funext hu

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
