import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorBookBounds
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealBookBobError
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealBookOutage
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianCoveringAverage
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SecrecyMajorants
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BinningExponents
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScaledComparison
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ComparisonAlgebra

/-! Reliability and strong secrecy for the actual clipped Gaussian posterior code. -/

open MeasureTheory ProbabilityTheory Real Filter InfoTheory InfoTheory.Bridge Function unitInterval
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- At strict Gaussian binning rates a deterministic sequence of books
gives peak-power codes with both error and absolute leakage tending to zero. -/
theorem gaussian_binning_codes {P Q A B R J τ : ℝ} {p : ℝ × ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 < A) (hB : 0 < B)
    (hp : p ∈ feasible P Q) (hr : 0 < residual p)
    (hPower : p.1+Q-2*p.2*sqrt Q < P) (ℓ : ℝ)
    (hR : 0 ≤ R) (hJ : 0 ≤ J) (hτ : R+J < τ)
    (hState : comparisonStateInfo p.1 p.2 ℓ < J)
    (hEve : comparisonReceiverInfo B p.1 p.2 ℓ < J)
    (hBob : τ < comparisonReceiverInfo A p.1 p.2 ℓ) :
    let r := residual p
    let k := p.2
    let u := r+(k-ℓ)^2
    let a := sqrt u
    let b (X : ℝ) := sqrt (1+X⁻¹*(r+k^2))
    let c (X : ℝ) := sqrt (1+X⁻¹*(ℓ^2*r/u))/b X
    let ρ (X : ℝ) := (sqrt X)⁻¹*(1+ℓ*(k-ℓ)/u)*a/b X
    let M (n : ℕ) := Fin (⌊exp (n*R)⌋₊ - 1 + 1)
    let F (n : ℕ) := Fin (⌊exp (n*J)⌋₊ - 1 + 1)
    ∃ (code : ∀ n, GaussianWiretapBlockCode n P Q A B)
      (book : ∀ n, M n × F n → V n)
      (draw : ∀ n, BookState (M n) (F n) n → I → F n)
      (hd : ∀ n, Measurable (uncurry (draw n))),
      let physical (n : ℕ) := posteriorBookCode (Q := Q) (A := A) (B := B)
        hP ℓ a (b A) (ρ A) (c A) (n*τ) (book n) (draw n) (hd n)
      (∀ n z, volume.map (draw n z) =
        bookPosteriorKernel (toMeasure ProbDist.uniform) a 1 ((k-ℓ)/a) (sqrt (r/u)) z) ∧
      (∀ n, code n = physical n) ∧
      (∀ n, (code n).extraMessages + 1 = ⌊exp (n*R)⌋₊) ∧
      Tendsto (fun (n : ℕ) => (normalizedObservationLaw (physical n)).real
        {q | packingDecoder (blockLog (gaussianIota a (b A) (ρ A) (c A))) (n*τ)
          (q.2.1,book n) ≠ some q.1}) atTop (𝓝 0) ∧
      Tendsto (fun n => (code n).error) atTop (𝓝 0) ∧
      Tendsto (fun n => (blockMutualInformation (code n).eveLaw).toReal) atTop (𝓝 0) ∧
      ∀ n z, blockPower ((code n).signal z) ≤ (n:ℝ)*P := by
  let r := residual p
  let k := p.2
  let u := r+(k-ℓ)^2
  let a := sqrt u
  let d := (k-ℓ)/u
  let v := (r/u).toNNReal
  let b (X : ℝ) := sqrt (1+X⁻¹*(r+k^2))
  let c (X : ℝ) := sqrt (1+X⁻¹*(ℓ^2*r/u))/b X
  let ρ (X : ℝ) := (sqrt X)⁻¹*(1+ℓ*(k-ℓ)/u)*a/b X
  let cS := sqrt (r/u)
  let ρS := (k-ℓ)/a
  let m (n : ℕ) := ⌊exp (n*R)⌋₊ - 1
  let l (n : ℕ) := ⌊exp (n*J)⌋₊ - 1
  have hm n : m n+1 = ⌊exp (n*R)⌋₊ := Nat.sub_add_cancel (gaussian_binning_count hR n).1
  have hl n : l n+1 = ⌊exp (n*J)⌋₊ := Nat.sub_add_cancel (gaussian_binning_count hJ n).1
  let M n := Fin (m n+1)
  let F n := Fin (l n+1)
  let C n := M n × F n → V n
  let U n : Measure (M n) := toMeasure ProbDist.uniform
  let ν n : Measure (F n) := toMeasure ProbDist.uniform
  let W n : Measure (C n) := Measure.pi (fun _ => books (normalSD a) n)
  haveI (n : ℕ) : IsProbabilityMeasure (U n) := inferInstanceAs
    (IsProbabilityMeasure (toMeasure (ProbDist.uniform (α := M n))))
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) := inferInstanceAs
    (IsProbabilityMeasure (toMeasure (ProbDist.uniform (α := F n))))
  haveI (n : ℕ) : IsProbabilityMeasure (W n) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : M n × F n => books (normalSD a) n)))
  have hν (n : ℕ) (i : F n) : ν n {i} = ((l n+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp [ν, toMeasure_singleton, ProbDist.uniform, F, one_div]
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg Inv.inv (ENNReal.ofReal_natCast (l n+1))
  have hU (n : ℕ) (j : M n) : U n {j} = (Fintype.card (M n) : ℝ≥0∞)⁻¹ := by
    simp [U, toMeasure_singleton, ProbDist.uniform, M, one_div]
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg Inv.inv (ENNReal.ofReal_natCast (m n+1))
  have hDraw (n : ℕ) : ∃ f : BookState (M n) (F n) n → I → F n,
      Measurable (uncurry f) ∧ (∀ z, volume.map (f z) = bookPosteriorKernel (ν n) a 1 ρS cS z) := by
    obtain ⟨f,hf,h,_⟩ := exists_bookPosterior_sampler (M := M n) (ν n) (by simpa [F] using hν n)
      a 1 ρS cS
    exact ⟨f,hf,h⟩
  choose draw hd hdraw using hDraw
  let code n (w : C n) := posteriorBookCode (Q := Q) (A := A) (B := B) hP
    ℓ a (b A) (ρ A) (c A) (n*τ) w (draw n) (hd n)
  let G n := books (normalSD 1) n
  let H n := books (normalSD (b B)) n
  let PNorm n (w : C n) := (normalizedObservationLaw (code n w)).map (fun q => (q.1,q.2.2))
  have hPNorm (n : ℕ) (w : C n) : IsProbabilityMeasure (PNorm n w) :=
    (normalizedEve_information (code n w) hB).1
  let Ideal n (w : C n) := idealBookPrimitives (U n) (ν n) d v w
  let Out n (w : C n) := (Ideal n w).real {x | (n:ℝ)*P < blockPower (rawBookInput Q ℓ w x)}
  let Err n (w : C n) := ((Ideal n w).map (idealBookObservations ℓ A B w)).real
    {q | packingDecoder (blockLog (gaussianIota a (b A) (ρ A) (c A))) (n*τ) (q.2.1,w) ≠ some q.1}
  let loss n b ρ c N (w : C n) := ∑ j, (U n {j}).toReal *
    (tvDist (coveredOutput N (fun y => exp (blockLog (gaussianIota a b ρ c) y))
      (fun i => w (j,i))) N/2)
  let State n := loss n 1 ρS cS (G n)
  let Eve n := loss n (b B) (ρ B) (c B) (H n)
  have hVa : 0 < p.1+Q-2*p.2*sqrt Q := by
    dsimp [residual] at hr
    nlinarith [sq_nonneg (p.2-sqrt Q),sq_sqrt hQ]
  have hpv : r+k^2 = p.1 := by unfold r k residual; ring
  have hInfoEq (X : ℝ) : comparisonReceiverInfo X p.1 p.2 ℓ =
      log (1+X⁻¹*(r+k^2))/2 - log (1+X⁻¹*(ℓ^2*r/u))/2 := by
    unfold comparisonReceiverInfo gaussianRate comparisonConditionalVariance comparisonAuxiliaryVariance
    change log (1+p.1/X)/2-log (1+(ℓ^2*r/u)/X)/2 = _
    rw [hpv, div_eq_mul_inv p.1 X, div_eq_mul_inv (ℓ^2*r/u) X,
      mul_comm p.1, mul_comm (ℓ^2*r/u)]
  obtain ⟨γR,hγR,hPack⟩ := idealBook_bob_error hr hA k ℓ B ((hInfoEq A) ▸ hBob)
  obtain ⟨γP,hγP,hOut⟩ := gaussian_peak_outage hVa hPower
  obtain ⟨ha,hcS,hρS,hInfoS⟩ := ComparisonLaw.stateLikelihood_geometry hr k ℓ
  obtain ⟨_,hb,hc,hρ,hInfo⟩ := unitBookReceiver_geometry hr hB k ℓ
  have hJS : -log cS < J := hInfoS.trans_lt hState
  have hJE : -log (c B) < J := hInfo.trans_lt ((hInfoEq B) ▸ hEve)
  obtain ⟨γS,hγS,hCoverS⟩ := gaussian_covering_average ha one_pos hcS hρS hJS hJ
  obtain ⟨γE,hγE,hCoverE⟩ := gaussian_covering_average ha hb hc hρ hJE hJ
  have hO (n : ℕ) : Integrable (Out n) (W n) ∧ (∫ w, Out n w ∂W n) ≤ exp (-(n:ℝ)*γP) := by
    obtain ⟨hi,he⟩ := idealBook_outage hQ hp hr ℓ n (m n+1) (l n) (U n) (ν n)
    exact ⟨hi,he.trans_le (hOut n)⟩
  have hS (n : ℕ) : Integrable (State n) (W n) ∧
      (∫ w, State n w ∂W n) ≤ 2*exp (-(n:ℝ)*γS) := by
    exact hCoverS n (m n+1) (U n) (l n+1) (hl n)
  have hE (n : ℕ) : Integrable (Eve n) (W n) ∧
      (∫ w, Eve n w ∂W n) ≤ 2*exp (-(n:ℝ)*γE) := by
    exact hCoverE n (m n+1) (U n) (l n+1) (hl n)
  have hD (n : ℕ) : Integrable (Err n) (W n) ∧
      (∫ w, Err n w ∂W n) ≤ exp (-(n:ℝ)*γR) + exp (-(n:ℝ)*(τ-R-J)) := by
    obtain ⟨hi,he⟩ := hPack n (m n+1) (l n) (U n) (ν n)
    refine ⟨hi,he.trans (add_le_add_right ?_ _)⟩
    have h := binning_false_alarm hR hJ τ n
    rw [← hm n, ← hl n] at h
    exact_mod_cast h
  let BErr n (w : C n) := Err n w + Out n w + 2*State n w
  let BTV n (w : C n) := Eve n w + Out n w + 2*State n w
  let ErasureError n (w : C n) := (normalizedObservationLaw (code n w)).real
    {q | packingDecoder (blockLog (gaussianIota a (b A) (ρ A) (c A))) (n*τ)
      (q.2.1,w) ≠ some q.1}
  have hIB (n : ℕ) : Integrable (BErr n) (W n) := ((hD n).1.add (hO n).1).add ((hS n).1.const_mul 2)
  have hIT (n : ℕ) : Integrable (BTV n) (W n) := ((hE n).1.add (hO n).1).add ((hS n).1.const_mul 2)
  have hPoint (n : ℕ) (w : C n) :
      ErasureError n w ≤ BErr n w ∧ tvDist (PNorm n w) ((U n).prod (H n))/2 ≤ BTV n w :=
    posteriorBookCode_bounds hP hQ hA hB hr k ℓ (n*τ) w (ν n) (hν n)
      (draw n) (hd n) (hdraw n)
  let β := min γP (min γS γE)
  have hβ : 0 < β := lt_min hγP (lt_min hγS hγE)
  have hSmall (n : ℕ) (x : ℝ) (hb : β ≤ x) : exp (-(n:ℝ)*x) ≤ exp (-(n:ℝ)*β) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hOutB n := (hO n).2.trans (hSmall n γP (min_le_left _ _))
  have hStateB n := (hS n).2.trans (mul_le_mul_of_nonneg_left
    (hSmall n γS ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num : (0:ℝ) ≤ 2))
  have hEveB n := (hE n).2.trans (mul_le_mul_of_nonneg_left
    (hSmall n γE ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num : (0:ℝ) ≤ 2))
  have hTVBudget (n : ℕ) : (∫ w, BTV n w ∂W n) ≤ 7*exp (-(n:ℝ)*β) := by
    change (∫ w, (Eve n + Out n) w + 2*State n w ∂W n) ≤ _
    rw [integral_add ((hE n).1.add (hO n).1) ((hS n).1.const_mul 2)]
    simp only [Pi.add_apply]
    rw [integral_add (hE n).1 (hO n).1, integral_const_mul]
    linarith [hEveB n,hOutB n,hStateB n]
  have hErrBudget (n : ℕ) : (∫ w, BErr n w ∂W n) ≤
      exp (-(n:ℝ)*γR) + exp (-(n:ℝ)*(τ-R-J)) + 5*exp (-(n:ℝ)*β) := by
    change (∫ w, (Err n + Out n) w + 2*State n w ∂W n) ≤ _
    rw [integral_add ((hD n).1.add (hO n).1) ((hS n).1.const_mul 2)]
    simp only [Pi.add_apply]
    rw [integral_add (hD n).1 (hO n).1, integral_const_mul]
    linarith [(hD n).2,hOutB n,hStateB n]
  have hBound : Tendsto (fun n : ℕ =>
      exp (-(n:ℝ)*γR) + exp (-(n:ℝ)*(τ-R-J)) + 5*exp (-(n:ℝ)*β)) atTop (𝓝 0) := by
    simpa using ((binning_exp_decay hγR).add (binning_exp_decay (by linarith : 0 < τ-R-J))).add
      ((binning_exp_decay hβ).const_mul (5:ℝ))
  have hELim : Tendsto (fun n => ∫ w, BErr n w ∂W n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
      (fun n => integral_nonneg (fun w => measureReal_nonneg.trans (hPoint n w).1)) hErrBudget
  have hLog (n : ℕ) : log (Fintype.card (M n) : ℝ) ≤ (n:ℝ)*R := by
    simpa only [M, Fintype.card_fin, hm n] using (gaussian_binning_count hR n).2.2
  have hFst (n : ℕ) (w : C n) : (PNorm n w).fst = U n :=
    (normalizedEve_information (code n w) hB).2.1
  obtain ⟨w,hEr,hLeak⟩ := @select_reliable_secret_books C M V
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    W inferInstance PNorm hPNorm U inferInstance H inferInstance
    ErasureError BErr BTV β R hβ (by simp [M]) hU hFst hIB hIT
    (fun _ _ => measureReal_nonneg) (fun n w => (hPoint n w).1) (fun n w => (hPoint n w).2)
    hELim (Eventually.of_forall hTVBudget) (Eventually.of_forall hLog)
  have hInfo' (n : ℕ) : jointInformation (PNorm n (w n)) =
      blockMutualInformation (code n (w n)).eveLaw := (normalizedEve_information (code n (w n)) hB).2.2
  have hOperationalError : Tendsto (fun n => (code n (w n)).error) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEr
      (fun _ => measureReal_nonneg) (fun n => posteriorBookCode_error hP
        ℓ a (b A) (ρ A) (c A) (n*τ) (w n) (draw n) (hd n))
  refine ⟨fun n => code n (w n), w, draw, hd, hdraw, fun _ => rfl, fun n => hm n, hEr,
    hOperationalError, ?_, ?_⟩
  · exact Tendsto.congr (fun n => congrArg ENNReal.toReal (hInfo' n)) hLeak
  · intro n z
    exact (posteriorBookCode_constraints hP ℓ a (b A) (ρ A) (c A) (n*τ)
      (w n) (draw n) (hd n)).2 z

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``gaussian_binning_codes
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "gaussian_binning_codes depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
