import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderStationary

/-! Exact sign moments of the stationary first-order input. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable (Q : FirstOrder)

lemma FirstOrder.first_law (b : Bool) :
    ((Q.law 1).map (bitAt 0)).pmf b = Q.start b := by
  have he : av (Q.law 1) (fun x => if bitAt 0 x = b then 1 else 0) = Q.start b := by
    unfold av
    rw [← (Fin.consEquiv fun _ : Fin 1 => Bool).sum_comp,Fintype.sum_prod_type]
    cases b <;> simp [law,weight,bitAt]
  simpa [av] using ((sum_pmf_mul_comp (Q.law 1) (bitAt 0)
    (fun u => if u = b then (1:ℝ) else 0)).symm.trans he)

theorem FirstOrder.bias : Q.source.bias = Q.q/(2-Q.q) := by
  change 1-2*((Q.law 1).map (bitAt 0)).pmf true = _
  rw [Q.first_law]
  have hp := Q.denom_pos
  simp only [start,↓reduceIte]
  field_simp
  ring

lemma FirstOrder.row_sign (a b : Bool) :
    ∑ c : Bool, Q.row b c * spin (c ^^ a) =
      Q.q*spin a - (1-Q.q)*spin (b ^^ a) := by
  cases a <;> cases b <;> simp [row,spin] <;> ring

def FirstOrder.correlation (k : ℕ) :=
  av (Q.law (k+1)) (fun x => spin (x (Fin.last k) ^^ x 0))

lemma FirstOrder.correlation_step (k : ℕ) :
    Q.correlation (k+1) = Q.q*Q.source.bias - (1-Q.q)*Q.correlation k := by
  have he : av (Q.law (k+1)) (fun x => spin (x 0)) = Q.source.bias := by
    have h := Q.source.moments.single (k+1) 0 (by omega)
    rw [← av_sign] at h
    simpa [bitAt,source] using h
  have h0 (x : Words (k+1)) (b : Bool) : (Fin.snoc x b : Words (k+2)) 0 = x 0 := by
    rw [show (0 : Fin (k+2)) = (0 : Fin (k+1)).castSucc from rfl,Fin.snoc_castSucc]
  unfold correlation
  rw [Q.av_snoc,← he,← av_scale,← av_scale,← av_sub]
  simp only [Fin.snoc_last,h0,Q.row_sign]
  rfl

theorem FirstOrder.correlation_eq (k : ℕ) : Q.correlation k =
    Q.source.bias^2+(1-Q.source.bias^2)*(-(1-Q.q))^k := by
  have hb : (2-Q.q)*Q.source.bias = Q.q := by
    rw [Q.bias,mul_div_cancel₀ _ Q.denom_pos.ne']
  induction k with
  | zero =>
    have he : (fun x : Words 1 => spin (x (Fin.last 0) ^^ x 0)) = fun _ => 1 := by
      funext x
      rw [show (Fin.last 0) = 0 from rfl]
      cases x 0 <;> rfl
    unfold correlation
    rw [he,av_const]
    ring
  | succ k ih =>
    rw [Q.correlation_step,ih,pow_succ _ k]
    linarith only [congrArg (fun z => z*Q.source.bias) hb]

theorem FirstOrder.lag (k : ℕ) : Q.source.r k =
    (-1:ℝ)^k*(Q.source.bias^2+(1-Q.source.bias^2)*(-(1-Q.q))^k) := by
  rw [← Q.correlation_eq]
  unfold StationaryInput.r
  rw [← av_sign]
  simp [bitAt,correlation,source,Fin.last]

end
run_cmd do
  for result in #[``FirstOrder.first_law, ``FirstOrder.bias, ``FirstOrder.row_sign, ``FirstOrder.correlation_step,
      ``FirstOrder.correlation_eq, ``FirstOrder.lag] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
