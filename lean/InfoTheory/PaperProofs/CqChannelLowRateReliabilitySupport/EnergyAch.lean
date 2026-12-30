import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.EnergyCont

/-!
# Lemma 2(b): `F_±(R) ≤ E_±(R)` for every `R > 0` (given Holevo's eq. (7))

Holevo's square-root-weighted rule (cited input `HolevoSRMBound`) on a list of size `M' ≥ 2M`
gives individual errors `p_e(i) ≤ ∑_{j≠i} e^{-d_{ij}}`; by Markov's inequality at least `M'/2 ≥ M`
codewords have `p_e(i) ≤ 4 S(L)`, so `P_e^*(n, M) ≤ 4 S(L)` (`PeStar_le_four`).  Taking `L` the
first `n` coordinates of an optimal list of length `n + k` with `e^{kR} ≥ 4` gives
`P_e^*(n, ⌈e^{nR}⌉) ≤ 4 z_min^{-k} S^*(n+k, ⌈e^{(n+k)R}⌉)` (`PeStar_le_shift`), and the exponents
are compared by a fixed index shift.  No continuity of `F_±` is needed.
-/

open scoped BigOperators Topology
open Filter

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d)

/-- Holevo's rule plus Markov's inequality: from a list of size `M' ≥ 2M` with positive pair
energy there is an `(n, M)` code with maximal error at most `4 S(L)`. -/
theorem PeStar_le_four (hH : HolevoSRMBound) {n M M' : ℕ} (hM : 0 < M) (hMM : 2 * M ≤ M')
    (L : Fin M' → Fin n → X) (hS : 0 < pairEnergy W L) :
    PeStar W n M ≤ 4 * pairEnergy W L := by
  obtain ⟨Λ, hΛ, hsum, herr⟩ := hH X d W n M' L
  have hM' : 0 < M' := by omega
  set C0 : Code W n M' := Code.ofSubPOVM L Λ hΛ hsum hM'
  set S := pairEnergy W L
  set g : Fin M' → ℝ := fun i => ∑ l ∈ Finset.univ.erase i, affProd W (L i) (L l)
  have hle : ∀ i, C0.errProb i ≤ g i := by
    intro i
    refine (Code.ofSubPOVM_errProb_le L Λ hΛ hsum hM' i).trans ((herr i).trans_eq ?_)
    exact Finset.sum_congr rfl fun l _ => trace_sqrt_prodState W _ _
  have hg : ∑ i, g i = 2 * M' * S := by
    have h := sum_erase_eq_two_mul (Finset.univ : Finset (Fin M'))
      (fun i j => affProd W (L i) (L j)) (fun i j => affProd_symm W _ _)
    simp only [g]
    rw [h]
    have hM'0 : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM'.ne'
    simp only [S, pairEnergy, Finset.sum_filter]
    field_simp
  set G := Finset.univ.filter (fun i => C0.errProb i ≤ 4 * S)
  set B := Finset.univ.filter (fun i => ¬ C0.errProb i ≤ 4 * S)
  have hB : (B.card : ℝ) * (4 * S) ≤ 2 * M' * S := by
    calc (B.card : ℝ) * (4 * S) = ∑ _i ∈ B, 4 * S := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, C0.errProb i :=
          Finset.sum_le_sum fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i, C0.errProb i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => C0.errProb_nonneg i)
      _ ≤ ∑ i, g i := Finset.sum_le_sum fun i _ => hle i
      _ = _ := hg
  have hBc : (B.card : ℝ) * 2 ≤ M' := by nlinarith
  have hsplit : G.card + B.card = M' := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have hGc : M ≤ G.card := by
    have h1 : (G.card : ℝ) + B.card = M' := by exact_mod_cast hsplit
    have h2 : (2 * M : ℝ) ≤ M' := by exact_mod_cast hMM
    have : (M : ℝ) ≤ G.card := by nlinarith
    exact_mod_cast this
  obtain ⟨T, hTG, hTc⟩ := Finset.exists_subset_card_eq hGc
  set e : Fin M ↪ Fin M' := (T.orderEmbOfFin hTc).toEmbedding
  have hmem : ∀ k, e k ∈ T := fun k => by simpa [e] using Finset.orderEmbOfFin_mem T hTc k
  calc PeStar W n M ≤ (C0.restrict e hM).maxErr := PeStar_le _
    _ ≤ 4 * S := Code.restrict_maxErr_le_of C0 e hM fun k => (Finset.mem_filter.mp (hTG (hmem k))).2

/-- Index shift `k = ⌈ln 4 / R⌉` with `e^{kR} ≥ 4`. -/
noncomputable def kR (R : ℝ) : ℕ := ⌈Real.log 4 / R⌉₊

lemma two_msgSize_le {R : ℝ} (hR : 0 < R) (n : ℕ) : 2 * msgSize R n ≤ msgSize R (n + kR R) := by
  have hk : Real.log 4 ≤ kR R * R := by
    have := Nat.le_ceil (Real.log 4 / R)
    rw [div_le_iff₀ hR] at this; exact this
  have h4 : (4 : ℝ) ≤ Real.exp (kR R * R) := by
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hk
  have h1 : (1 : ℝ) ≤ Real.exp (n * R) := Real.one_le_exp (by positivity)
  have hM := msgSize_lt R n
  have hM' := le_msgSize R (n + kR R)
  have hsplit : Real.exp (((n + kR R : ℕ) : ℝ) * R) = Real.exp (n * R) * Real.exp (kR R * R) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have : (2 * msgSize R n : ℝ) ≤ msgSize R (n + kR R) := by
    rw [hsplit] at hM'
    nlinarith
  exact_mod_cast this

section Ach

variable [Nonempty X] (hz : ∀ x y, 0 < affinity W x y)
include hz

/-- `P_e^*(n, ⌈e^{nR}⌉) ≤ 4 z_min^{-k} S^*(n+k, ⌈e^{(n+k)R}⌉)`. -/
theorem PeStar_le_shift (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    PeStar W n (msgSize R n) ≤
      4 * SStar W (n + kR R) (msgSize R (n + kR R)) / zmin W ^ kR R := by
  have hzp := zmin_pos W hz
  obtain ⟨L, hL⟩ := exists_opt W (n + kR R) (msgSize R (n + kR R))
  set L' := fun i => trunc (L i)
  have htr := pairEnergy_trunc W hzp.le (zmin_le W) L
  have hMM := two_msgSize_le hR n
  have hpos : 0 < pairEnergy W L' := by
    have h2 : 2 ≤ msgSize R (n + kR R) := le_trans (by have := msgSize_pos R n; omega) hMM
    have hge := SStar_ge W hzp.le (zmin_le W) (n := n) (M := msgSize R (n + kR R)) (by omega)
    have h2' : (2 : ℝ) ≤ msgSize R (n + kR R) := by exact_mod_cast h2
    have : 0 < ((msgSize R (n + kR R) : ℝ) - 1) / 2 * zmin W ^ n := by
      have := pow_pos hzp n; nlinarith
    exact lt_of_lt_of_le this (hge.trans (SStar_le_pairEnergy W L'))
  have h4 := PeStar_le_four W hH (msgSize_pos R n) hMM L' hpos
  refine h4.trans ?_
  rw [← hL, le_div_iff₀ (pow_pos hzp _)]
  nlinarith

/-- The exponent identity behind the shift. -/
lemma expo_PeStar_ge (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    ((((n : ℝ) + kR R) / n * ys W R (n + kR R) - (((n : ℝ) + kR R) / n - 1) * 0 -
      (Real.log 4 + kR R * dmax W) / n : ℝ) : EReal) ≤ expo (PeStar W n (msgSize R n)) n := by
  have hzp := zmin_pos W hz
  have hS := SStar_pos W hz hR (n := n + kR R) (by omega)
  set S := SStar W (n + kR R) (msgSize R (n + kR R))
  have hq : 0 < 4 * S / zmin W ^ kR R := by positivity
  refine le_trans ?_ (expo_anti hq (PeStar_le_shift W hz hH hR n) n)
  rw [expo_of_pos hq, EReal.coe_le_coe_iff]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnk : ((n + kR R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.log_div (by positivity) (pow_pos hzp _).ne', Real.log_mul (by norm_num) hS.ne',
    Real.log_pow]
  unfold ys dmax
  push_cast at hnk ⊢
  apply le_of_eq
  field_simp
  ring

/-- **Lemma 2(b)**, lower branch: `F_-(R) ≤ E_-(R)` for every `R > 0`
(given Holevo (2000), eq. (7)). -/
theorem Fminus_le_Eminus (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R) :
    Fminus W R ≤ Eminus W R := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro c hc
  have hc' : (c : EReal) < liminf (fun n => (ys W R n : EReal)) atTop := by
    rwa [← Fminus_eq W hz hR]
  have h := liminf_transfer (ys W R) (fun n => expo (PeStar W n (msgSize R n)) n)
    (fun n => ((n : ℝ) + kR R) / n) 1 0 (fun n => n + kR R)
    (fun n => (Real.log 4 + kR R * dmax W) / n) (tendsto_add_div _)
    (Eventually.of_forall fun n => by positivity) (tendsto_add_atTop_nat _)
    (tendsto_const_div_atTop_nhds_zero_nat _)
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have := expo_PeStar_ge W hz hH hR hn
      push_cast at this ⊢
      exact this) hc'
  simpa [Eminus] using h

/-- **Lemma 2(b)**, upper branch: `F_+(R) ≤ E_+(R)` for every `R > 0`
(given Holevo (2000), eq. (7)). -/
theorem Fplus_le_Eplus (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R) :
    Fplus W R ≤ Eplus W R := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro c hc
  have hc' : (c : EReal) < limsup (fun n => (ys W R n : EReal)) atTop := by
    rwa [← Fplus_eq W hz hR]
  set k := kR R
  have hθ : Tendsto (fun m : ℕ => (((m - k : ℕ) : ℝ) + k) / (m - k : ℕ)) atTop (𝓝 1) :=
    (tendsto_add_div _).comp (tendsto_sub_atTop_nat k)
  have hε : Tendsto (fun m : ℕ => (Real.log 4 + k * dmax W) / (m - k : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_sub_atTop_nat k)
  have h := limsup_transfer (ys W R) (fun n => expo (PeStar W n (msgSize R n)) n)
    (fun m => (((m - k : ℕ) : ℝ) + k) / (m - k : ℕ)) 1 0 (fun m => m - k)
    (fun m => (Real.log 4 + k * dmax W) / (m - k : ℕ)) hθ
    (Eventually.of_forall fun n => by positivity) (tendsto_sub_atTop_nat k) hε
    (by
      filter_upwards [eventually_gt_atTop k] with m hm
      have hn : 0 < m - k := by omega
      have := expo_PeStar_ge W hz hH hR hn
      have hmk : m - k + kR R = m := by simp only [k]; omega
      rw [hmk] at this
      exact this) hc'
  simpa [Eplus] using h

/-- Eq. (holevo-line): `E_-(R) ≥ -ln Q(P) - R` for every probability vector `P` and every
`R > 0` (so `E_-(R) ≥ a - R`). -/
theorem Eminus_ge_random (hH : HolevoSRMBound) {R : ℝ} (hR : 0 < R) (P : X → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1) :
    ((-Real.log (∑ x, ∑ x', P x * P x' * affinity W x x') - R : ℝ) : EReal) ≤ Eminus W R :=
  (Fminus_ge_random W hz hR P hP0 hP).trans (Fminus_le_Eminus W hz hH hR)

end Ach

end InfoTheory.PaperProofs.CqChannelLowRateReliability
