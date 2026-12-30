import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.EntropyTools
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedOrder
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Private
import Lean.Util.CollectAxioms

/-! Unit conversion and one-use lower bounds for the existing regularized capacities. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.SuperactivationQubitChannels
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder

noncomputable section

variable {X B E : Type} [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem vnEntropyNat_eq_log_two_mul_S {ρ : Matrix X X ℂ} (hρ : IsState ρ) :
    vnEntropyNat ρ = Real.log 2 * S ρ := by
  rw [S_eq hρ, vnEntropyNat, dite_eq_left hρ.1.isHermitian, shannonEntropy,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -(if 0 < hρ.1.isHermitian.eigenvalues i then
    hρ.1.isHermitian.eigenvalues i * Real.log (hρ.1.isHermitian.eigenvalues i) else 0) =
    Real.log 2 * negPLogP (hρ.1.isHermitian.eigenvalues i)
  by_cases h : 0 < hρ.1.isHermitian.eigenvalues i
  · simp only [h, ite_true, negPLogP, not_le.mpr h, ite_false, log2]
    field_simp [(Real.log_pos one_lt_two).ne']
  · simp [negPLogP, h, le_of_not_gt h]

omit [DecidableEq X] in
private lemma ensemble_average_state {I : Type} [Fintype I]
    (w : ProbDist I) (ρ : I → Op X) (hρ : ∀ x, IsState (ρ x)) :
    IsState (∑ x, (w.pmf x : ℂ) • ρ x) := by
  refine ⟨Matrix.posSemidef_sum _ fun x _ =>
    (hρ x).1.smul (Complex.zero_le_real.mpr (w.nonneg x)), ?_⟩
  have hTrace (x : I) : (ρ x).trace = 1 := (hρ x).2
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hTrace, mul_one]
  rw [← Complex.ofReal_sum, w.sum_one, Complex.ofReal_one]

private lemma holevoNat_ensemble {I : Type} [Fintype I]
    (w : ProbDist I) (ρ : I → Op X) (hρ : ∀ x, IsState (ρ x)) :
    holevoNat w.pmf ρ = Real.log 2 *
      (S (∑ x, (w.pmf x : ℂ) • ρ x) - ∑ x, w.pmf x * S (ρ x)) := by
  rw [holevoNat_eq_vnEntropyNat w.nonneg (fun x => (hρ x).1)]
  rw [vnEntropyNat_eq_log_two_mul_S (ensemble_average_state w ρ hρ), mul_sub, Finset.mul_sum]
  simp_rw [fun x => vnEntropyNat_eq_log_two_mul_S (hρ x)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ensemble_gain_in_nats (N : Chan X B E) (s : Ensemble X) :
    Real.log 2 * s.gain N =
      holevoNat s.p.pmf (fun x => N.out (s.ρ x)) -
        holevoNat s.p.pmf (fun x => N.env (s.ρ x)) := by
  rw [holevoNat_ensemble _ _ (fun x => N.out_state (s.state x)),
    holevoNat_ensemble _ _ (fun x => N.env_state (s.state x))]
  simp [Ensemble.gain, Ensemble.holevo, mul_sub]

private lemma ensemble_gain_bound (N : Chan X B E) (s : Ensemble X) :
    s.gain N ≤ log2 (Fintype.card B) + log2 (Fintype.card E) := by
  have hB (x : Fin s.count) : IsState (N.out (s.ρ x)) := N.out_state (s.state x)
  have hE (x : Fin s.count) : IsState (N.env (s.ρ x)) := N.env_state (s.state x)
  have hBavg := S_le (ensemble_average_state s.p _ hB)
  have hEavg := S_nonneg (ensemble_average_state s.p _ hE)
  have hBsum : 0 ≤ ∑ x, s.p.pmf x * S (N.out (s.ρ x)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (s.p.nonneg x) (S_nonneg (hB x))
  have hEsum : ∑ x, s.p.pmf x * S (N.env (s.ρ x)) ≤ log2 (Fintype.card E) := by
    calc
      _ ≤ ∑ x, s.p.pmf x * log2 (Fintype.card E) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (S_le (hE x)) (s.p.nonneg x)
      _ = _ := by rw [← Finset.sum_mul, s.p.sum_one, one_mul]
  unfold Ensemble.gain Ensemble.holevo
  linarith

private lemma privateCap_bounded (N : Chan X B E) :
    BddAbove {r : ℝ | ∃ n : ℕ, 0 < n ∧
      ∃ s : Ensemble (Fin n → X), s.gain (N.power n) / (n : ℝ) = r} := by
  use log2 (Fintype.card B) + log2 (Fintype.card E)
  rintro _ ⟨n, hn, s, rfl⟩
  apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).2
  have h := ensemble_gain_bound (N.power n) s
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log2, Real.log_pow] at h ⊢
  exact h.trans_eq (by ring)

private lemma weighted_conjugation {I U V : Type} [Fintype I] [Fintype U]
    (c : I → ℂ) (A : Matrix V U ℂ) (ρ : I → Op U) :
    (∑ i, c i • (A * ρ i * Aᴴ)) = A * (∑ i, c i • ρ i) * Aᴴ := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem ensemble_gain_le_privateCap (N : Chan X B E) (s : Ensemble X) :
    s.gain N ≤ N.privateCap := by
  let a := basisMap (constOne X)
  let b := basisMap (constOne B)
  let e := basisMap (constOne E)
  have hSim : Simulation N (N.power 1) a b e := by
    apply relabel (constOne X) (constOne B) (constOne E)
    intro i j x
    simp [Chan.power, constOne]
  let t : Ensemble (Fin 1 → X) :=
    ⟨s.count, s.p, fun i => a * s.ρ i * aᴴ, fun i => (s.state i).conj hSim.input⟩
  have hGain : t.gain (N.power 1) = s.gain N := by
    unfold Ensemble.gain Ensemble.holevo
    change
      (S (∑ i, (s.p.pmf i : ℂ) • (N.power 1).out (a * s.ρ i * aᴴ)) -
        ∑ i, s.p.pmf i * S ((N.power 1).out (a * s.ρ i * aᴴ))) -
      (S (∑ i, (s.p.pmf i : ℂ) • (N.power 1).env (a * s.ρ i * aᴴ)) -
        ∑ i, s.p.pmf i * S ((N.power 1).env (a * s.ρ i * aᴴ))) = _
    simp_rw [hSim.out, hSim.env]
    rw [weighted_conjugation, weighted_conjugation]
    simp_rw [S_iso _ hSim.receiver, S_iso _ hSim.environment]
  apply le_csSup (privateCap_bounded N)
  exact ⟨1, zero_lt_one, t, by simpa using hGain⟩

theorem regularized_private_nonneg [Nonempty X] (N : Chan X B E) : 0 ≤ N.privateCap := by
  let x := Classical.arbitrary X
  let ρ := projector (fun i => if i = x then 1 else 0)
  let s : Ensemble X := ⟨1, ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩,
    fun _ => ρ, fun _ => projector_state (point_norm x)⟩
  have hZero : s.gain N = 0 := by
    simp [Ensemble.gain, Ensemble.holevo, s]
  simpa [hZero] using ensemble_gain_le_privateCap N s

theorem ensemble_le_singleLetterPrivateInfo_nats (N : Chan X B E) (s : Ensemble X) :
    Real.log 2 * s.gain N ≤ singleLetterPrivateInfo N.out N.env := by
  unfold singleLetterPrivateInfo
  apply le_csSup
  · refine ⟨Real.log 2 * N.privateCap, ?_⟩
    rintro _ ⟨m, w, ρ, hw, hwSum, hρ, rfl⟩
    let t : Ensemble X := ⟨m, ⟨w, hw, hwSum⟩, ρ, hρ⟩
    have h := mul_le_mul_of_nonneg_left (ensemble_gain_le_privateCap N t)
      (Real.log_pos one_lt_two).le
    rwa [ensemble_gain_in_nats] at h
  · exact ⟨s.count, s.p.pmf, s.ρ, s.p.nonneg, s.p.sum_one, s.state, ensemble_gain_in_nats N s⟩

theorem singleLetterPrivateInfo_le_privateCap_nats [Nonempty X] (N : Chan X B E) :
    singleLetterPrivateInfo N.out N.env ≤ Real.log 2 * N.privateCap := by
  apply csSup_le
  · let x := Classical.arbitrary X
    let ρ := projector (fun i => if i = x then 1 else 0)
    have hρ : IsState ρ := projector_state (point_norm x)
    refine ⟨0, 1, fun _ => 1, fun _ => ρ, fun _ => zero_le_one, by simp, fun _ => hρ, ?_⟩
    rw [holevoNat_single _ (N.out_state hρ), holevoNat_single _ (N.env_state hρ), sub_zero]
  · rintro _ ⟨m, w, ρ, hw, hwSum, hρ, rfl⟩
    let s : Ensemble X := ⟨m, ⟨w, hw, hwSum⟩, ρ, hρ⟩
    have h := mul_le_mul_of_nonneg_left (ensemble_gain_le_privateCap N s)
      (Real.log_pos one_lt_two).le
    rwa [ensemble_gain_in_nats] at h

end

run_cmd do
  for result in #[``vnEntropyNat_eq_log_two_mul_S, ``ensemble_gain_in_nats,
      ``ensemble_gain_le_privateCap, ``regularized_private_nonneg,
      ``ensemble_le_singleLetterPrivateInfo_nats, ``singleLetterPrivateInfo_le_privateCap_nats] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
