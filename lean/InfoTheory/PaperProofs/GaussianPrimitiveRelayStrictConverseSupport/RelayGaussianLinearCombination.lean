import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryGaussian

/-! A finite unit linear combination of independent Gaussian vectors is standard. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem gam_smul_of_sq_eq_one {n : ℕ} {a : ℝ} (ha : a ^ 2 = 1) :
    (gam n 1).map (fun x => a • x) = gam n 1 := by
  have hLin := gam_linear_combination_standard n a 0 (by simpa using ha)
  have hA : Measurable (fun x : V n => a • x) := (measurable_const (a := a)).smul measurable_id
  simp only [zero_smul, add_zero] at hLin
  change ((gam n 1).prod (gam n 1)).map ((fun x => a • x) ∘ Prod.fst) = _ at hLin
  rw [← Measure.map_map hA measurable_fst, Measure.map_fst_prod, measure_univ, one_smul] at hLin
  exact hLin

/-- Mapping independent standard Gaussian vectors by a finite unit vector of weights
gives a standard Gaussian vector. -/
theorem gam_finset_unit_linear_combination (n : ℕ) {j : ℕ} (a : Fin j → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) :
    (Measure.pi (fun _ : Fin j => gam n 1)).map
      (fun z : Fin j → V n => ∑ i, a i • z i) = gam n 1 := by
  induction j with
  | zero => simp at ha
  | succ j ih =>
    let γ := gam n 1
    let ν := Measure.pi fun _ : Fin j => γ
    let e : (Fin (j + 1) → V n) ≃ᵐ V n × (Fin j → V n) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => V n) 0
    have hE : (Measure.pi (fun _ : Fin (j + 1) => γ)).map e = γ.prod ν := by
      simpa [e, ν, Fin.succAbove_zero] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => γ) 0).map_eq
    have hParts (z : Fin (j + 1) → V n) : e z = (z 0, fun i => z i.succ) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
      rfl
    let b := ∑ i : Fin j, a i.succ ^ 2
    have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hab : a 0 ^ 2 + b = 1 := by simpa [Fin.sum_univ_succ, b] using ha
    obtain hZero | hPos := eq_or_lt_of_le hb
    · have hTail (i : Fin j) : a i.succ = 0 := by
        have hLe : a i.succ ^ 2 ≤ b :=
          Finset.single_le_sum (fun k _ => sq_nonneg (a k.succ)) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (hZero.symm ▸ hLe) (sq_nonneg _))
      have ha0 : a 0 ^ 2 = 1 := by simpa [← hZero] using hab
      have hFn : (fun z : Fin (j + 1) → V n => ∑ i, a i • z i) =
          (fun p : V n × (Fin j → V n) => a 0 • p.1) ∘ e := by
        funext z
        simp [hParts, Fin.sum_univ_succ, hTail]
      have hA : Measurable (fun x : V n => a 0 • x) := (measurable_const (a := a 0)).smul measurable_id
      have hB : Measurable (fun p : V n × (Fin j → V n) => a 0 • p.1) :=
        hA.comp measurable_fst
      rw [hFn, ← Measure.map_map hB e.measurable, hE]
      change (γ.prod ν).map ((fun x : V n => a 0 • x) ∘ Prod.fst) = γ
      rw [← Measure.map_map hA measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      exact gam_smul_of_sq_eq_one ha0
    · let r := Real.sqrt b
      let w (i : Fin j) := a i.succ / r
      let W (z : Fin j → V n) := ∑ i, w i • z i
      have hr : 0 < r := Real.sqrt_pos.mpr hPos
      have hr2 : r ^ 2 = b := Real.sq_sqrt hb
      have hw : ∑ i, w i ^ 2 = 1 := by
        simp_rw [w, div_pow, ← Finset.sum_div, hr2]
        exact div_self hPos.ne'
      have hW : Measurable W := Finset.measurable_fun_sum _ fun i _ =>
        (measurable_const (a := w i)).smul (measurable_pi_apply i)
      have hWLaw : ν.map W = γ := ih w hw
      let F (p : V n × V n) := a 0 • p.1 + r • p.2
      let T := Prod.map (id : V n → V n) W
      have hF : Measurable F :=
        ((measurable_const (a := a 0)).smul measurable_fst).add
          ((measurable_const (a := r)).smul measurable_snd)
      have hT : Measurable T := measurable_fst.prodMk (hW.comp measurable_snd)
      have hFn : (fun z : Fin (j + 1) → V n => ∑ i, a i • z i) = F ∘ T ∘ e := by
        funext z
        simp only [Function.comp_apply, hParts, T, Prod.map_apply, id_eq, F, W, Fin.sum_univ_succ]
        rw [Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, show r * w i = a i.succ by dsimp [w]; field_simp [hr.ne']]
      rw [hFn, ← Measure.map_map hF (hT.comp e.measurable), ← Measure.map_map hT e.measurable,
        hE, ← Measure.map_prod_map γ ν measurable_id hW, Measure.map_id, hWLaw]
      exact gam_linear_combination_standard n (a 0) r (by rwa [hr2])

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
