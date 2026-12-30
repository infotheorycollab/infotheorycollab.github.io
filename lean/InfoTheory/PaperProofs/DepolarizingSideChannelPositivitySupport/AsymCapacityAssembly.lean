import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymCapacityChannels
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymCapacityRates
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymCapacityThreshold
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Partner
import Lean.Util.CollectAxioms

/-! Operational assembly for the fixed-side-channel positivity theorem. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.SuperactivationQubitChannels
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder

noncomputable section

variable {X B : Type} [Fintype X] [Fintype B] [DecidableEq X] [DecidableEq B]
  [Nonempty X] [Nonempty B]

omit [DecidableEq B] [Nonempty X] [Nonempty B] in
private lemma swap_channel_out_env (N : Chan X B B)
    (hs : ∀ b e x, N.V (b, e) x = N.V (e, b) x) (n : ℕ)
    (ρ : Op (Fin n → X)) : (N.power n).out ρ = (N.power n).env ρ := by
  have hP (b e : Fin n → B) (x : Fin n → X) :
      (N.power n).V (b, e) x = (N.power n).V (e, b) x := by
    simp only [Chan.power, Matrix.of_apply]
    exact Finset.prod_congr rfl fun i _ => hs (b i) (e i) (x i)
  ext i j
  simp only [Chan.out, Chan.env, trR, trL, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [hP i e, hP j e]

theorem swap_channel_privateCap_zero (N : Chan X B B)
    (hs : ∀ b e x, N.V (b, e) x = N.V (e, b) x) : N.privateCap = 0 := by
  apply le_antisymm _ (regularized_private_nonneg N)
  unfold Chan.privateCap
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨n, _, s, rfl⟩
  have h : s.gain (N.power n) = 0 := by
    have hMaps : (N.power n).out = (N.power n).env :=
      funext (swap_channel_out_env N hs n)
    rw [Ensemble.gain, hMaps, sub_self]
  rw [h, zero_div]

theorem swap_channel_Qss_zero (hSSW : SSW) (N : Chan X B B)
    (hs : ∀ b e x, N.V (b, e) x = N.V (e, b) x) : N.Qss = 0 := by
  apply le_antisymm _ (N.Q_nonneg.trans (hSSW.1 N))
  unfold Chan.Qss
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨n, d, _, _, M, _, hSym, rfl⟩
  have hFlip : flipBC (post N (twinSide d) M) = post N (twinSide d) M := by
    ext ⟨⟨b, i⟩, e, j⟩ a
    simp only [flipBC, Matrix.submatrix_apply, Prod.swap_prod_mk, post, sideV,
      Matrix.mul_apply, Matrix.of_apply, twinSide, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, id_eq, Fintype.sum_prod_type,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun x _ => by rw [hs, hSym]
  have h := coh_flip (post N (twinSide d) M)
  rw [hFlip] at h
  linarith

private theorem asym_side_swap (b e : Fin 2) (x : Fin 3) :
    asymCapacitySide.V (b, e) x = asymCapacitySide.V (e, b) x :=
  (V_sym_swap_symm b e x).symm

private theorem asym_partner_swap (b e : Option ErasureInput × Fin 2)
    (x : ErasureInput × Fin 3) :
    asymCapacityPartner.V (b, e) x = asymCapacityPartner.V (e, b) x := by
  change eraseEntry b.1 e.1 x.1 * V_sym (b.2, e.2) x.2 =
    eraseEntry e.1 b.1 x.1 * V_sym (e.2, b.2) x.2
  rw [V_sym_swap_symm, show eraseEntry b.1 e.1 x.1 = eraseEntry e.1 b.1 x.1 by
    simp only [eraseEntry, add_comm]]

private theorem noise_le_one_of_lt_asymPStar {p : ℝ} (hp : p < asymPStar) : p ≤ 1 :=
  hp.le.trans (asymPStar_spec.1.2.trans (by norm_num [pStarHi]))

/-- The full open noise interval uses the certified discriminant monotonicity.
The operational symmetric-side comparison uses Smith–Smolin–Winter,
Theorem 2 and Lemma 3, through the existing `SSW` interface. All capacities below use bits. -/
theorem thm_asym_capacity_exact (hSSW : SSW)
    (hMiddle : StrictMonoOn discriminantG (Set.Icc (471 / 2000 : ℝ) (589 / 2500)))
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < asymPStar) :
    let N := asymCapacityDepol p hp0 (noise_le_one_of_lt_asymPStar hp)
    let M := asymCapacitySide.tensor N
    let J := asymCapacityPartner.tensor N
    let P1 := singleLetterPrivateInfo M.out M.env / Real.log 2
    (0 < P1 ∧ P1 ≤ M.privateCap) ∧
    (0 < J.Q1 ∧ J.Q1 ≤ J.Q ∧ J.Q ≤ N.Qss) ∧
    (0 < N.Q ∨ (N.Q = 0 ∧ asymCapacityPartner.Q = 0 ∧ 0 < J.Q)) ∧
    (0 < N.privateCap ∨ (N.privateCap = 0 ∧ asymCapacitySide.privateCap = 0 ∧ 0 < M.privateCap)) := by
  dsimp only
  let N := asymCapacityDepol p hp0 (noise_le_one_of_lt_asymPStar hp)
  let M := asymCapacitySide.tensor N
  let J := asymCapacityPartner.tensor N
  let G := asymCapacityErasure.tensor M
  have hLog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨q, hpq, hq0, hq34, hQ2, hg⟩ := exists_asym_witness_parameter hMiddle hp
  obtain ⟨⟨ρ, hρ, hGain⟩, ⟨Ω, hΩ, hCoh⟩⟩ := thm_asym_pos_full hp0 hpq hq0 hq34 hQ2 hg
  let s : Ensemble (Fin 3 × Fin 2) :=
    ⟨2, ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩, ρ, hρ⟩
  have hNatGain : 0 < Real.log 2 * s.gain M := by
    rw [ensemble_gain_in_nats]
    exact hGain
  have hP1 : 0 < singleLetterPrivateInfo M.out M.env / Real.log 2 :=
    div_pos (hNatGain.trans_le (ensemble_le_singleLetterPrivateInfo_nats M s)) hLog
  have hP : singleLetterPrivateInfo M.out M.env / Real.log 2 ≤ M.privateCap := by
    apply (div_le_iff₀ hLog).2
    rw [mul_comm]
    exact singleLetterPrivateInfo_le_privateCap_nats M
  have hOut : G.out Ω = erasureTensorOut (V_asymDepol p) Ω :=
    erasure_tensor_receiver M Ω
  have hEnv : G.env Ω = erasureTensorEnv (V_asymDepol p) Ω :=
    erasure_tensor_environment M Ω
  have hNatCoh : 0 < Real.log 2 * G.ic Ω := by
    rw [Chan.ic, mul_sub, ← vnEntropyNat_eq_log_two_mul_S (G.out_state hΩ),
      ← vnEntropyNat_eq_log_two_mul_S (G.env_state hΩ), hOut, hEnv]
    exact hCoh
  have hGQ1 : 0 < G.Q1 := ((mul_pos_iff_of_pos_left hLog).1 hNatCoh).trans_le (G.ic_le_Q1 hΩ)
  have hJQ1 : 0 < J.Q1 := by
    change 0 < ((asymCapacityErasure.tensor asymCapacitySide).tensor N).Q1
    rw [Chan.Q1_assoc]
    exact hGQ1
  have hPartner : asymCapacityPartner.Qss = 0 :=
    swap_channel_Qss_zero hSSW asymCapacityPartner asym_partner_swap
  have hQss : J.Q ≤ N.Qss := by
    have h := hSSW.1 J
    change J.Q ≤ (asymCapacityPartner.tensor N).Qss at h
    rwa [hSSW.2, hPartner, zero_add] at h
  refine ⟨⟨hP1, hP⟩, ⟨hJQ1, J.Q1_le_Q, hQss⟩, ?_, ?_⟩
  · rcases N.Q_nonneg.eq_or_lt with hZero | hPos
    · refine Or.inr ⟨hZero.symm, ?_, hJQ1.trans_le J.Q1_le_Q⟩
      exact le_antisymm ((hSSW.1 asymCapacityPartner).trans_eq hPartner)
        asymCapacityPartner.Q_nonneg
    · exact Or.inl hPos
  · rcases (regularized_private_nonneg N).eq_or_lt with hZero | hPos
    · exact Or.inr ⟨hZero.symm, swap_channel_privateCap_zero asymCapacitySide asym_side_swap,
        hP1.trans_le hP⟩
    · exact Or.inl hPos

end

run_cmd do
  for result in #[``swap_channel_privateCap_zero, ``swap_channel_Qss_zero,
      ``thm_asym_capacity_exact] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
