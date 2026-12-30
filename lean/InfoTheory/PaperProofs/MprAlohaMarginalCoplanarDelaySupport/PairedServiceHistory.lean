import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.HarrisFKG
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.BinaryServiceCovariance
import Lean.Util.CollectAxioms

/-! Signed covariance for tests of the two projections of paired service histories. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

def serviceHistoryFst {n : ℕ} (u : Fin n → Bool × Bool) : Fin n → Bool := fun i => (u i).1

def serviceHistorySnd {n : ℕ} (u : Fin n → Bool × Bool) : Fin n → Bool := fun i => (u i).2

def servicePairDet (w : Bool × Bool → ℝ) : ℝ :=
  w (false, false) * w (true, true) - w (true, false) * w (false, true)

@[simp] theorem serviceHistoryFst_cons {n : ℕ} (b : Bool × Bool) (u : Fin n → Bool × Bool) :
    serviceHistoryFst (Fin.cons b u) = Fin.cons b.1 (serviceHistoryFst u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [serviceHistoryFst]

@[simp] theorem serviceHistorySnd_cons {n : ℕ} (b : Bool × Bool) (u : Fin n → Bool × Bool) :
    serviceHistorySnd (Fin.cons b u) = Fin.cons b.2 (serviceHistorySnd u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [serviceHistorySnd]

private theorem service_history_step {n : ℕ} (w : Bool × Bool → ℝ)
    (hw : ∀ b, 0 ≤ w b) (σ : ℝ) (f g : (Fin (n+1) → Bool) → ℝ)
    (hTail : ∀ b : Bool × Bool, 0 ≤ σ *
      (prodExpect w (fun u : Fin n → Bool × Bool =>
        f (Fin.cons b.1 (serviceHistoryFst u)) * g (Fin.cons b.2 (serviceHistorySnd u))) -
       prodExpect w (fun u : Fin n → Bool × Bool => f (Fin.cons b.1 (serviceHistoryFst u))) *
        prodExpect w (fun u : Fin n → Bool × Bool => g (Fin.cons b.2 (serviceHistorySnd u))))) :
    let F := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
      f (Fin.cons b (serviceHistoryFst u)))
    let G := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
      g (Fin.cons b (serviceHistorySnd u)))
    σ * mprBinaryCovariance w F G ≤
      σ * (prodExpect w (fun u => f (serviceHistoryFst u) * g (serviceHistorySnd u)) -
        prodExpect w (fun u => f (serviceHistoryFst u)) *
          prodExpect w (fun u => g (serviceHistorySnd u))) := by
  intro F G
  let J := fun b : Bool × Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
    f (Fin.cons b.1 (serviceHistoryFst u)) * g (Fin.cons b.2 (serviceHistorySnd u)))
  have hJ (b : Bool × Bool) : σ * (F b.1 * G b.2) ≤ σ * J b := by
    have hb := hTail b
    change 0 ≤ σ * (J b - F b.1 * G b.2) at hb
    rw [mul_sub] at hb
    exact sub_nonneg.mp hb
  rw [prodExpect_succ w (fun u => f (serviceHistoryFst u) * g (serviceHistorySnd u)),
    prodExpect_succ w (fun u => f (serviceHistoryFst u)),
    prodExpect_succ w (fun u => g (serviceHistorySnd u))]
  simp only [serviceHistoryFst_cons, serviceHistorySnd_cons]
  change σ * ((∑ b, w b * F b.1 * G b.2) - (∑ b, w b * F b.1) * (∑ b, w b * G b.2)) ≤
    σ * ((∑ b, w b * J b) - (∑ b, w b * F b.1) * (∑ b, w b * G b.2))
  simp only [mul_sub, Finset.mul_sum]
  apply sub_le_sub_right
  apply Finset.sum_le_sum
  intro b _
  calc
    σ * (w b * F b.1 * G b.2) = w b * (σ * (F b.1 * G b.2)) := by ring
    _ ≤ w b * (σ * J b) := mul_le_mul_of_nonneg_left (hJ b) (hw b)
    _ = σ * (w b * J b) := by ring

/-- Independent paired marks preserve the sign of the one-slot interaction
for any decreasing tests of their respective coordinate histories. -/
theorem mpr_service_history_signed_cov (w : Bool × Bool → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hs : ∑ b, w b = 1) (σ : ℝ)
    (hσ : 0 ≤ σ * servicePairDet w) :
    ∀ {n : ℕ} (f g : (Fin n → Bool) → ℝ), CoordAntitone f → CoordAntitone g →
      σ * (prodExpect w (fun u => f (serviceHistoryFst u) * g (serviceHistorySnd u)) -
        prodExpect w (fun u => f (serviceHistoryFst u)) *
          prodExpect w (fun u => g (serviceHistorySnd u))) ≥ 0 := by
  intro n
  induction n with
  | zero =>
    intro f g _ _
    have hf (u : Fin 0 → Bool × Bool) : f (serviceHistoryFst u) = f (fun i => Fin.elim0 i) :=
      congrArg f (Subsingleton.elim _ _)
    have hg (u : Fin 0 → Bool × Bool) : g (serviceHistorySnd u) = g (fun i => Fin.elim0 i) :=
      congrArg g (Subsingleton.elim _ _)
    simp_rw [hf, hg, prodExpect_const w hs]
    simp
  | succ n ih =>
    intro f g hf hg
    let F := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
      f (Fin.cons b (serviceHistoryFst u)))
    let G := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
      g (Fin.cons b (serviceHistorySnd u)))
    have hF : F true ≤ F false := by
      unfold F prodExpect
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hf _ _ ?_) (prodWeight_nonneg hw u)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hG : G true ≤ G false := by
      unfold G prodExpect
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hg _ _ ?_) (prodWeight_nonneg hw u)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hbase : 0 ≤ σ * mprBinaryCovariance w F G := by
      rw [mpr_binary_covariance_det w hs F G]
      change 0 ≤ σ * (servicePairDet w * (F true - F false) * (G true - G false))
      rw [show σ * (servicePairDet w * (F true - F false) * (G true - G false)) =
        (σ * servicePairDet w) * ((F true - F false) * (G true - G false)) by ring]
      exact mul_nonneg hσ (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hF) (sub_nonpos.mpr hG))
    apply hbase.trans (service_history_step w hw σ f g ?_)
    intro b
    exact ih (fun x => f (Fin.cons b.1 x)) (fun x => g (Fin.cons b.2 x))
      (fun x y hxy => hf _ _ (fun i => Fin.cases le_rfl hxy i))
      (fun x y hxy => hg _ _ (fun i => Fin.cases le_rfl hxy i))

/-- The law of total covariance leaves the explicit last-mark term after
the signed conditional covariance of the older marks is dropped. -/
theorem mpr_service_history_last_mark_bound {n : ℕ} (w : Bool × Bool → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hs : ∑ b, w b = 1) (σ : ℝ)
    (hσ : 0 ≤ σ * servicePairDet w) (f g : (Fin (n+1) → Bool) → ℝ)
    (hf : CoordAntitone f) (hg : CoordAntitone g) :
    let F := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
      f (Fin.cons b (serviceHistoryFst u)))
    let G := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
      g (Fin.cons b (serviceHistorySnd u)))
    σ * mprBinaryCovariance w F G ≤
      σ * (prodExpect w (fun u => f (serviceHistoryFst u) * g (serviceHistorySnd u)) -
        prodExpect w (fun u => f (serviceHistoryFst u)) *
          prodExpect w (fun u => g (serviceHistorySnd u))) := by
  apply service_history_step w hw σ f g
  intro b
  exact mpr_service_history_signed_cov w hw hs σ hσ
    (fun x => f (Fin.cons b.1 x)) (fun x => g (Fin.cons b.2 x))
    (fun x y hxy => hf _ _ (fun i => Fin.cases le_rfl hxy i))
    (fun x y hxy => hg _ _ (fun i => Fin.cases le_rfl hxy i))

open Lean Elab Command in
run_cmd do
  for n in [``serviceHistoryFst_cons, ``serviceHistorySnd_cons, ``mpr_service_history_signed_cov,
      ``mpr_service_history_last_mark_bound] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
