import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowNLetter

/-! # Operational flow converse and its two-auxiliary specialization -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Operational (map_fst_eq_fst map_snd_eq_snd shannonEntropy_map_of_injective)
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations (probDist_map_pair_fst probDist_map_pair_snd)

private lemma flow_signal_first_marginal {M K Y : Type*} [Fintype M] [Fintype K] [Fintype Y]
    (Q : ProbDist (M × Y)) (signal : M → K) :
    (Q.map (fun p => (signal p.1, p.2))).fst = Q.fst.map signal := by
  rw [probDist_map_pair_fst, ← map_fst_eq_fst Q, map_comp_eq]
  rfl

private lemma flow_estErrorProb_signal {M K Y : Type*}
    [Fintype M] [Fintype K] [Fintype Y] [DecidableEq K]
    (Q : ProbDist (M × Y)) (signal : M → K) (decoder : Y → K) :
    estErrorProb (Q.map (fun t => (signal t.1, t.2))) decoder =
      ∑ m : M, ∑ y : Y, if decoder y ≠ signal m then Q.pmf (m, y) else 0 := by
  let f (t : K × Y) := if decoder t.2 ≠ t.1 then (1 : ℝ) else 0
  have h := sum_pmf_mul_comp Q (fun t => (signal t.1, t.2)) f
  unfold estErrorProb
  rw [Fintype.sum_prod_type] at h
  simp only [f, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type] at h
  rw [Fintype.sum_prod_type]
  refine (Eq.trans ?_ h.symm)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hDec : decoder y ≠ k
  · simp only [ite_eq_left hDec]
  · simp only [ite_eq_right hDec]

private lemma flow_decoder_error_on_injected_channel {M K X Y Ω : Type*}
    [Fintype M] [Fintype K] [Fintype X] [Fintype Y] [Fintype Ω] [DecidableEq K]
    (W : DMC X Y) (V : DMC X Ω) (ι : Y → Ω) (hι : Function.Injective ι)
    (hMatch : ∀ x y, V.trans x (ι y) = W.trans x y)
    (hZero : ∀ x z, (∀ y, ι y ≠ z) → V.trans x z = 0)
    {n : ℕ} (P : ProbDist M) (enc : M → Fin n → X) (signal : M → K)
    (dec : (Fin n → Y) → K) (dec' : (Fin n → Ω) → K)
    (hDec : ∀ y : Fin n → Y, dec' (fun i => ι (y i)) = dec y) :
    estErrorProb (((dmcPrecomp (V.power n) enc).joint P).map (fun t => (signal t.1, t.2))) dec' =
      ∑ m, P.pmf m * ∑ y : Fin n → Y, if dec y ≠ signal m then (W.power n).trans (enc m) y else 0 := by
  classical
  rw [flow_estErrorProb_signal]
  refine Finset.sum_congr rfl fun m _ => ?_
  let emb (y : Fin n → Y) (i : Fin n) := ι (y i)
  have hEmb : Function.Injective emb := fun a b h => funext fun i => hι (congrFun h i)
  let f (z : Fin n → Ω) :=
    if dec' z ≠ signal m then ((dmcPrecomp (V.power n) enc).joint P).pmf (m, z) else 0
  change (∑ z, f z) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun a _ b _ h => hEmb h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hProduct : (V.power n).trans (enc m) (emb y) = (W.power n).trans (enc m) y := by
      change (∏ i : Fin n, V.trans (enc m i) (ι (y i))) = _
      exact Finset.prod_congr rfl fun i _ => hMatch (enc m i) (y i)
    have hLift : dec' (emb y) = dec y := hDec y
    simp only [f, hLift, DMC.joint, dmcPrecomp, hProduct, mul_ite, mul_zero]
  · intro z _ hNot
    have hOut : ∃ i : Fin n, ∀ y : Y, ι y ≠ z i := by
      by_contra! h
      apply hNot
      exact Finset.mem_image.mpr ⟨fun i => (h i).choose, Finset.mem_univ _, funext fun i => (h i).choose_spec⟩
    obtain ⟨i, hi⟩ := hOut
    have hz : (V.power n).trans (enc m) z = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hZero (enc m i) (z i) hi)
    simp [f, DMC.joint, dmcPrecomp, hz]

/-- **Theorem 2, operational converse (`eq:flow_bound`):**
For any finite DMBC `W : BroadcastChannel X Y Z`, any valid `FlowParams`, and any finite DMC
family `ch : V → DMC X Ω` whose `uY` and `uZ` channels embed the marginals `W_Y` and `W_Z` via
injections `ιY : Y → Ω` and `ιZ : Z → Ω`, every `(R₁, R₂) ∈ bcCapacityRegion W` satisfies
`R₁ + R₂ ≤ sup_{p_X} flowObjective fp ch p_X`. -/
theorem flow_converse_operational {X Y Z Ω V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype Ω] [Fintype V] [DecidableEq V] {uY uZ : V}
    (W : BroadcastChannel X Y Z) (fp : FlowParams V uY uZ) (ch : V → DMC X Ω)
    (ιY : Y → Ω) (hιY : Function.Injective ιY)
    (hY : ∀ x y, (ch uY).trans x (ιY y) = (Known.Operational.marginalFst W).trans x y)
    (ιZ : Z → Ω) (hιZ : Function.Injective ιZ)
    (hZ : ∀ x z, (ch uZ).trans x (ιZ z) = (Known.Operational.marginalSnd W).trans x z)
    (p : ℝ × ℝ) (hp : p ∈ bcCapacityRegion W) :
    p.1 + p.2 ≤ sSup (Set.range (flowObjective fp ch)) := by
  classical
  -- Reduce from closure to IsBCAchievable
  suffices hach : ∀ q : ℝ × ℝ, IsBCAchievable W q.1 q.2 → q.1 + q.2 ≤ sSup (Set.range (flowObjective fp ch)) by
    exact closure_minimal (fun q hq => hach q hq)
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const) hp
  rintro ⟨R₁, R₂⟩ ⟨hR₁, hR₂, hcode⟩
  set B := sSup (Set.range (flowObjective fp ch)) with hBdef
  by_contra hlt
  push Not at hlt
  -- X, Y, Z are nonempty from existence of a code
  have hX : Nonempty X := by
    obtain ⟨N, hN⟩ := hcode 1 one_pos
    obtain ⟨enc, _, _, _⟩ := hN (max N 1) (le_max_left _ _)
    exact ⟨enc ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)⟩⟩
  have hB0 : 0 ≤ B := by
    let enc₀ : Fin 1 → Fin 1 → Fin 1 → X := fun _ _ _ => Classical.choice hX
    let Q (u : V) : ProbDist ((Fin 1 × Fin 1) × (Fin 1 → Ω)) :=
      (dmcPrecomp ((ch u).power 1) (fun m : Fin 1 × Fin 1 => enc₀ m.1 m.2)).joint ProbDist.uniform
    have h1 := flow_nletter_operational_bound fp ch (M₁ := 1) (M₂ := 1) (n := 1) one_pos one_pos enc₀
    have hnn := add_nonneg
      (Bridge.mutualInfo_nonneg ((Q uY).map (fun t => (t.1.1, t.2))))
      (Bridge.mutualInfo_nonneg ((Q uZ).map (fun t => (t.1.2, t.2))))
    have h2 := hnn.trans h1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h2
    exact h2.trans (le_csSup (flowObjective_bddAbove fp ch) ⟨_, rfl⟩)
  set R := R₁ + R₂ with hRdef
  set Δ := R - B with hΔdef
  have hΔ : 0 < Δ := by linarith
  have hRpos : 0 < R := by linarith
  set δ : ℝ := min (1 / 2) (Δ / (4 * R)) with hδdef
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδR : δ * R ≤ Δ / 4 := by
    have h1 : δ ≤ Δ / (4 * R) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hRpos.le
    have heq : Δ / (4 * R) * R = Δ / 4 := by field_simp [hRpos.ne']
    exact heq ▸ h2
  obtain ⟨N, hN⟩ := hcode δ hδ_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (12 / Δ)
  set n := max N (max N₀ 1)
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos hn1)
  have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_left N₀ 1) (le_max_right N (max N₀ 1))
  have hnΔ : 12 < (n : ℝ) * Δ := (div_lt_iff₀ hΔ).mp (hN₀.trans_le hn_ge)
  let M₁ := Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊
  let M₂ := Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊
  have hc := hN n hnN
  dsimp only at hc
  obtain ⟨enc, dec₁, dec₂, herr⟩ := hc
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁pos⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂pos⟩⟩
  -- Auxiliary channel outputs for uY and uZ match W_Y and W_Z pushed forward by ιY and ιZ
  have hY_zero : ∀ x ω, (∀ y, ιY y ≠ ω) → (ch uY).trans x ω = 0 := fun x ω hnot => by
    have hsum1 : ∑ y : Y, (ch uY).trans x (ιY y) = 1 := by
      simp_rw [hY]; exact (Known.Operational.marginalFst W).sum_one x
    have hle : (ch uY).trans x ω + ∑ y : Y, (ch uY).trans x (ιY y) ≤ ∑ ω' : Ω, (ch uY).trans x ω' := by
      rw [← Finset.sum_image (f := fun ω' => (ch uY).trans x ω') (g := ιY) (fun a _ b _ h => hιY h)]
      have hmem : ω ∉ Finset.univ.image ιY := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnot
      rw [← Finset.sum_insert hmem]
      exact Finset.sum_le_univ_sum_of_nonneg fun ω' => (ch uY).nonneg x ω'
    rw [hsum1, (ch uY).sum_one x] at hle
    exact le_antisymm (by linarith) ((ch uY).nonneg x ω)
  have hZ_zero : ∀ x ω, (∀ z, ιZ z ≠ ω) → (ch uZ).trans x ω = 0 := fun x ω hnot => by
    have hsum1 : ∑ z : Z, (ch uZ).trans x (ιZ z) = 1 := by
      simp_rw [hZ]; exact (Known.Operational.marginalSnd W).sum_one x
    have hle : (ch uZ).trans x ω + ∑ z : Z, (ch uZ).trans x (ιZ z) ≤ ∑ ω' : Ω, (ch uZ).trans x ω' := by
      rw [← Finset.sum_image (f := fun ω' => (ch uZ).trans x ω') (g := ιZ) (fun a _ b _ h => hιZ h)]
      have hmem : ω ∉ Finset.univ.image ιZ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnot
      rw [← Finset.sum_insert hmem]
      exact Finset.sum_le_univ_sum_of_nonneg fun ω' => (ch uZ).nonneg x ω'
    rw [hsum1, (ch uZ).sum_one x] at hle
    exact le_antisymm (by linarith) ((ch uZ).nonneg x ω)
  -- Lift dec₁ and dec₂ to (Fin n → Ω) using left inverses of ιY and ιZ
  let dec₁' : (Fin n → Ω) → Fin M₁ := fun ωs =>
    if h : ∀ i : Fin n, ∃ y : Y, ιY y = ωs i then dec₁ (fun i => (h i).choose) else ⟨0, hM₁pos⟩
  let dec₂' : (Fin n → Ω) → Fin M₂ := fun ωs =>
    if h : ∀ i : Fin n, ∃ z : Z, ιZ z = ωs i then dec₂ (fun i => (h i).choose) else ⟨0, hM₂pos⟩
  set QY := ((Bridge.dmcPrecomp ((ch uY).power n) (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform).map (fun p => (p.1.1, p.2))
  set QZ := ((Bridge.dmcPrecomp ((ch uZ).power n) (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform).map (fun p => (p.1.2, p.2))
  -- The individual decoder errors are equal to those over the unpadded marginal channels.
  have herr1 : estErrorProb QY dec₁' ≤ δ := by
    have hDec (ys : Fin n → Y) : dec₁' (fun i => ιY (ys i)) = dec₁ ys := by
      have he : ∀ i : Fin n, ∃ y : Y, ιY y = ιY (ys i) := fun i => ⟨ys i, rfl⟩
      rw [show dec₁' (fun i => ιY (ys i)) = dec₁ (fun i => (he i).choose) from dif_pos he]
      congr 1
      funext i
      exact hιY (he i).choose_spec
    change estErrorProb (((dmcPrecomp ((ch uY).power n) (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint
      ProbDist.uniform).map (fun p => (p.1.1, p.2))) dec₁' ≤ δ
    rw [flow_decoder_error_on_injected_channel (Known.Operational.marginalFst W) (ch uY) ιY hιY hY hY_zero
      _ _ _ dec₁ dec₁' hDec]
    apply le_trans _ herr
    simp only [ProbDist.uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₂ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Known.Operational.sum_ite_fst_power W (enc m₁ m₂) (fun ys => dec₁ ys ≠ m₁)]
    refine Finset.sum_le_sum fun yz _ => ?_
    by_cases h : dec₁ (fun i => (yz i).1) ≠ m₁
    · simp [h]
    · simp only [h, ite_false]
      split_ifs
      · exact (W.power n).nonneg _ _
      · exact le_rfl
  have herr2 : estErrorProb QZ dec₂' ≤ δ := by
    have hDec (zs : Fin n → Z) : dec₂' (fun i => ιZ (zs i)) = dec₂ zs := by
      have he : ∀ i : Fin n, ∃ z : Z, ιZ z = ιZ (zs i) := fun i => ⟨zs i, rfl⟩
      rw [show dec₂' (fun i => ιZ (zs i)) = dec₂ (fun i => (he i).choose) from dif_pos he]
      congr 1
      funext i
      exact hιZ (he i).choose_spec
    change estErrorProb (((dmcPrecomp ((ch uZ).power n) (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint
      ProbDist.uniform).map (fun p => (p.1.2, p.2))) dec₂' ≤ δ
    rw [flow_decoder_error_on_injected_channel (Known.Operational.marginalSnd W) (ch uZ) ιZ hιZ hZ hZ_zero
      _ _ _ dec₂ dec₂' hDec]
    apply le_trans _ herr
    simp only [ProbDist.uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m₂ _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Known.Operational.sum_ite_snd_power W (enc m₁ m₂) (fun zs => dec₂ zs ≠ m₂)]
    refine Finset.sum_le_sum fun yz _ => ?_
    by_cases h : dec₂ (fun i => (yz i).2) ≠ m₂
    · simp [h]
    · simp only [h, ite_false]
      split_ifs
      · exact (W.power n).nonneg _ _
      · exact le_rfl
  have hUniform : (ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)) = ProbDist.uniform.prod ProbDist.uniform := by
    refine probDist_eq_of_pmf_eq fun _ => ?_
    simp only [ProbDist.uniform, ProbDist.prod, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv_rev]
    ring
  have hQY_fst : QY.fst = ProbDist.uniform := by
    simp only [QY, flow_signal_first_marginal, dmc_joint_fst, map_fst_eq_fst, hUniform]
    refine probDist_eq_of_pmf_eq fun m₁ => ?_
    change (∑ m₂, (ProbDist.uniform : ProbDist (Fin M₁)).pmf m₁ * (ProbDist.uniform : ProbDist (Fin M₂)).pmf m₂) = _
    rw [← Finset.mul_sum, ProbDist.uniform.sum_one, mul_one]
  have hQZ_fst : QZ.fst = ProbDist.uniform := by
    simp only [QZ, flow_signal_first_marginal, dmc_joint_fst, map_snd_eq_snd, hUniform]
    refine probDist_eq_of_pmf_eq fun m₂ => ?_
    change (∑ m₁, (ProbDist.uniform : ProbDist (Fin M₁)).pmf m₁ * (ProbDist.uniform : ProbDist (Fin M₂)).pmf m₂) = _
    rw [← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
  -- Fano bound: (1 - δ) * log2 M_r ≤ 1 + I(M_r; U_r^n) (holds even for M_r = 1 since log2 1 = 0!)
  have hfano : ∀ {M : ℕ} (hM : 0 < M) (Q0 : ProbDist (Fin M × (Fin n → Ω))) (dec : (Fin n → Ω) → Fin M),
      haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      Q0.fst = ProbDist.uniform → estErrorProb Q0 dec ≤ δ →
      (1 - δ) * log2 (M : ℝ) ≤ 1 + mutualInfo Q0 := by
    intro M hM Q0 dec hfst he
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    by_cases hM2 : 2 ≤ M
    · have hF := Bridge.fano_inequality Q0 dec (by simpa [Fintype.card_fin] using hM2)
      have hH : shannonEntropy Q0.fst = log2 (M : ℝ) := by
        rw [hfst, Known.shannonEntropy_uniform]; simp [Fintype.card_fin]
      have hbe : binaryEntropy (estErrorProb Q0 dec) ≤ 1 :=
        Known.binaryEntropy_le_one (estErrorProb_nonneg Q0 dec) (estErrorProb_le_one Q0 dec)
      have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      have hlog_le : log2 ((M : ℝ) - 1) ≤ log2 (M : ℝ) := by
        unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith only [hM2r]) (by linarith))
          (Real.log_pos one_lt_two).le
      have hlog_nn : 0 ≤ log2 (M : ℝ) := by
        unfold log2
        exact div_nonneg (Real.log_nonneg (by linarith only [hM2r])) (Real.log_pos one_lt_two).le
      have hmi : mutualInfo Q0 = shannonEntropy Q0.fst - condEntropy Q0 := by
        unfold mutualInfo condEntropy; ring
      have h1 : condEntropy Q0 ≤ 1 + δ * log2 (M : ℝ) := by
        have hmul : estErrorProb Q0 dec * log2 ((Fintype.card (Fin M) : ℝ) - 1) ≤ δ * log2 (M : ℝ) := by
          simp only [Fintype.card_fin]
          calc estErrorProb Q0 dec * log2 ((M : ℝ) - 1)
              ≤ estErrorProb Q0 dec * log2 (M : ℝ) := mul_le_mul_of_nonneg_left hlog_le (estErrorProb_nonneg _ _)
            _ ≤ δ * log2 (M : ℝ) := mul_le_mul_of_nonneg_right he hlog_nn
        linarith
      linarith
    · have hM1 : M = 1 := by omega
      subst hM1
      simp only [Nat.cast_one, log2, Real.log_one, zero_div, mul_zero]
      linarith [Bridge.mutualInfo_nonneg Q0]
  have hF1 := hfano hM₁pos QY dec₁' hQY_fst herr1
  have hF2 := hfano hM₂pos QZ dec₂' hQZ_fst herr2
  -- Combine with flow_nletter_operational_bound!
  have hflow := flow_nletter_operational_bound fp ch hM₁pos hM₂pos enc
  have hflow_B : ∑ i : Fin n, flowObjective fp ch (ProbDist.uniform.map (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2 i)) ≤
      (n : ℝ) * B := by
    calc _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => le_csSup (flowObjective_bddAbove fp ch) ⟨_, rfl⟩
      _ = (n : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Lower bound log2 M₁ + log2 M₂ ≥ n * R - 2
  have hp₁ : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.one_le_rpow (by norm_num) (mul_nonneg hn_r.le hR₁)
  have hp₂ : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := Real.one_le_rpow (by norm_num) (mul_nonneg hn_r.le hR₂)
  have hb₁ := BsscSumRateWindow.half_le_max_one_floor hp₁
  have hb₂ := BsscSumRateWindow.half_le_max_one_floor hp₂
  have hprod : (2 : ℝ) ^ ((n : ℝ) * R - 2) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have e : (2 : ℝ) ^ ((n : ℝ) * R - 2) =
        (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) := by
      rw [Real.rpow_sub (by norm_num), hRdef, mul_add, Real.rpow_add (by norm_num)]; norm_num; ring
    rw [e]; exact mul_le_mul hb₁ hb₂ (by positivity) (by positivity)
  have hlog_sum : (n : ℝ) * R - 2 ≤ log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R - 2) := by positivity
    have hl := Real.log_le_log hpos hprod
    rw [Real.log_rpow (by norm_num), Real.log_mul (Nat.cast_ne_zero.mpr hM₁pos.ne') (Nat.cast_ne_zero.mpr hM₂pos.ne')] at hl
    unfold log2
    rw [← add_div, le_div_iff₀ (Real.log_pos (by norm_num))]
    exact hl
  have hkey : (1 - δ) * ((n : ℝ) * R - 2) ≤ 2 + (n : ℝ) * B := by
    have := mul_le_mul_of_nonneg_left hlog_sum (by linarith : 0 ≤ 1 - δ)
    linarith
  have hδnR : δ * ((n : ℝ) * R) ≤ (n : ℝ) * Δ / 4 := by
    have := mul_le_mul_of_nonneg_left hδR hn_r.le; nlinarith
  have hexp : (n : ℝ) * Δ = (n : ℝ) * R - (n : ℝ) * B := by rw [hΔdef]; ring
  nlinarith

/-- The specialized two-auxiliary bound of Theorem 2 for any finite input alphabet.
The embeddings allow the receiver alphabets to share a common finite output type. -/
theorem fgk_lam_finite_operational_converse {X Y Z Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype Ω]
    (W : BroadcastChannel X Y Z) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ιY : Y → Ω) (hιY : Function.Injective ιY) (ιZ : Z → Ω) (hιZ : Function.Injective ιZ)
    (chY chZ chG chK : DMC X Ω)
    (hY : ∀ x y, chY.trans x (ιY y) = (Known.Operational.marginalFst W).trans x y)
    (hZ : ∀ x z, chZ.trans x (ιZ z) = (Known.Operational.marginalSnd W).trans x z)
    (p : ℝ × ℝ) (hp : p ∈ bcCapacityRegion W) :
    p.1 + p.2 ≤ sSup (Set.range
      (finiteFGKLam chY.mutualInfo chZ.mutualInfo chG.mutualInfo chK.mutualInfo lam)) := by
  let ch : TwoAuxNode → DMC X Ω := fun u => match u with
    | .Y => chY | .Z => chZ | .G => chG | .K => chK
  have hbdd (c d : DMC X Ω) : BddAbove (Set.range (fun r : ProbDist X =>
      ((1 - lam) / 2) * c.mutualInfo r - ((1 + lam) / 2) * d.mutualInfo r)) := by
    refine ⟨((1 - lam) / 2) * log2 (Fintype.card Ω), ?_⟩
    rintro _ ⟨r, rfl⟩
    haveI : Nonempty Ω := by
      by_contra h
      haveI : IsEmpty Ω := not_nonempty_iff.mp h
      have hs := (c.joint r).sum_one
      simp at hs
    have hc : c.mutualInfo r ≤ log2 (Fintype.card Ω) := by
      unfold DMC.mutualInfo mutualInfo
      have he := Bridge.shannonEntropy_le_log2_card (c.joint r).snd
      have hn := Known.shannonEntropy_fst_le (c.joint r)
      linarith
    have hd : 0 ≤ d.mutualInfo r := Bridge.mutualInfo_nonneg (d.joint r)
    exact (sub_le_self _ (mul_nonneg (by linarith) hd)).trans
      (mul_le_mul_of_nonneg_left hc (by linarith))
  have heq : flowObjective (twoAuxFlowParams lam h0 h1) ch =
      finiteFGKLam chY.mutualInfo chZ.mutualInfo chG.mutualInfo chK.mutualInfo lam :=
    funext fun r => twoAuxFlowObjective_eq_finiteFGKLam h0 h1 chY chZ chG chK
      (hbdd chK chG) (hbdd chG chK) r
  rw [← heq]
  exact flow_converse_operational W (twoAuxFlowParams lam h0 h1) ch ιY hιY hY ιZ hιZ hZ p hp

private noncomputable def mapDmcOutput {X B D : Type*} [Fintype X] [Fintype B] [Fintype D]
    (C : DMC X B) (f : B → D) : DMC X D where
  trans x d := ((Bridge.dmcRow C x).map f).pmf d
  nonneg x d := ((Bridge.dmcRow C x).map f).nonneg d
  sum_one x := ((Bridge.dmcRow C x).map f).sum_one

private lemma mapDmcOutput_trans {X B D : Type*} [Fintype X] [Fintype B] [Fintype D]
    (C : DMC X B) {f : B → D} (hf : Function.Injective f) (x : X) (b : B) :
    (mapDmcOutput C f).trans x (f b) = C.trans x b := by
  classical
  simp only [mapDmcOutput, ProbDist.map, Bridge.dmcRow, hf.eq_iff]
  simp

private lemma mapDmcOutput_mutualInfo {X B D : Type*} [Fintype X] [Fintype B] [Fintype D]
    (C : DMC X B) {f : B → D} (hf : Function.Injective f) (P : ProbDist X) :
    (mapDmcOutput C f).mutualInfo P = C.mutualInfo P := by
  classical
  have hjoint : (mapDmcOutput C f).joint P = (C.joint P).map (Prod.map id f) := by
    refine probDist_eq_of_pmf_eq fun ⟨x, d⟩ => ?_
    simp only [DMC.joint, mapDmcOutput, ProbDist.map, Bridge.dmcRow, Fintype.sum_prod_type,
      Prod.map, id_eq, Prod.mk.injEq]
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : f b = d <;> simp [h]
    · intro x' _ hx'
      simp [hx']
    · exact fun h => absurd (Finset.mem_univ x) h
  have hSnd : ((mapDmcOutput C f).joint P).snd = (C.joint P).snd.map f := by
    rw [hjoint]
    change ((C.joint P).map (fun t => (t.1, f t.2))).snd = _
    rw [probDist_map_pair_snd, ← map_snd_eq_snd (C.joint P), map_comp_eq]
    rfl
  have hInj : Function.Injective (Prod.map (id : X → X) f) := by
    intro p q h
    exact Prod.ext (congrArg (fun x : X × D => x.1) h) (hf (congrArg (fun x : X × D => x.2) h))
  unfold DMC.mutualInfo mutualInfo
  rw [dmc_joint_fst, dmc_joint_fst, hSnd, shannonEntropy_map_of_injective f hf, hjoint,
    shannonEntropy_map_of_injective (Prod.map id f) hInj]

/-- The general flow inequality permits a distinct finite output alphabet at each vertex.
Embedding in the disjoint union preserves each single-letter mutual information. -/
theorem flow_converse_finite_channels {X Y Z V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype V] [DecidableEq V] {uY uZ : V}
    (W : BroadcastChannel X Y Z) (fp : FlowParams V uY uZ)
    {Ω : V → Type*} [∀ u, Fintype (Ω u)] (ch : ∀ u, DMC X (Ω u))
    (eY : Y ≃ Ω uY) (eZ : Z ≃ Ω uZ)
    (hY : ∀ x y, (ch uY).trans x (eY y) = (Known.Operational.marginalFst W).trans x y)
    (hZ : ∀ x z, (ch uZ).trans x (eZ z) = (Known.Operational.marginalSnd W).trans x z)
    (p : ℝ × ℝ) (hp : p ∈ bcCapacityRegion W) :
    let obj := fun q : ProbDist X =>
      (∑ u : V, fp.mu u * (ch u).mutualInfo q) +
      ∑ r : Fin 2, ∑ u : V, ∑ v : V,
        ((fp.g r u v + fp.s r u v) * (ch u).mutualInfo q +
          (fp.t r u v - fp.g r u v) * (ch v).mutualInfo q +
          concaveEnv (fun q' => (fp.f r u v - fp.g r u v) *
            ((ch u).mutualInfo q' - (ch v).mutualInfo q') +
            concaveEnv (fun q'' => (fp.f r u v - fp.t r u v) * (ch v).mutualInfo q'' -
              (fp.f r u v + fp.s r u v) * (ch u).mutualInfo q'') q') q)
    p.1 + p.2 ≤ sSup (Set.range obj) := by
  classical
  intro obj
  let embed (u : V) (o : Ω u) : Sigma Ω := ⟨u, o⟩
  have hinj (u : V) : Function.Injective (embed u) := fun _ _ h => by simpa [embed] using h
  let padded (u : V) := mapDmcOutput (ch u) (embed u)
  have heq : flowObjective fp padded = obj := by
    funext q
    have hs (u : V) : (padded u).mutualInfo = (ch u).mutualInfo :=
      funext (mapDmcOutput_mutualInfo (ch u) (hinj u))
    simp only [flowObjective, obj, hs]
  rw [← heq]
  exact flow_converse_operational W fp padded
    (embed uY ∘ eY) ((hinj uY).comp eY.injective)
    (fun x y => (mapDmcOutput_trans (ch uY) (hinj uY) x (eY y)).trans (hY x y))
    (embed uZ ∘ eZ) ((hinj uZ).comp eZ.injective)
    (fun x z => (mapDmcOutput_trans (ch uZ) (hinj uZ) x (eZ z)).trans (hZ x z)) p hp

set_option maxHeartbeats 900000 in
/-- The two-auxiliary-receiver converse for independently typed finite output alphabets. -/
theorem bcSumCapacity_le_finiteFGKLam {X Y Z A B : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Nonempty X]
    (W : BroadcastChannel X Y Z) (G : DMC X A) (K : DMC X B)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    bcSumCapacity W ≤ sSup (Set.range (finiteFGKLam
      (Known.Operational.marginalFst W).mutualInfo (Known.Operational.marginalSnd W).mutualInfo
      G.mutualInfo K.mutualInfo lam)) := by
  let Ω := (Y ⊕ Z) ⊕ (A ⊕ B)
  let ιY : Y → Ω := fun y => .inl (.inl y)
  let ιZ : Z → Ω := fun z => .inl (.inr z)
  let ιG : A → Ω := fun a => .inr (.inl a)
  let ιK : B → Ω := fun b => .inr (.inr b)
  have hiY : Function.Injective ιY := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  have hiZ : Function.Injective ιZ := fun _ _ h => Sum.inr.inj (Sum.inl.inj h)
  have hiG : Function.Injective ιG := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have hiK : Function.Injective ιK := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  let CY := Known.Operational.marginalFst W
  let CZ := Known.Operational.marginalSnd W
  have hz : (0, 0) ∈ bcCapacityRegion W :=
    Known.Operational.Icc_prod_zero_subset_bcCapacityRegion W
      ⟨⟨le_rfl, Known.capacity_nonneg CY⟩, Set.mem_singleton 0⟩
  unfold bcSumCapacity
  refine csSup_le ⟨_, (0, 0), hz, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have h := fgk_lam_finite_operational_converse W h0 h1 ιY hiY ιZ hiZ
    (mapDmcOutput CY ιY) (mapDmcOutput CZ ιZ) (mapDmcOutput G ιG) (mapDmcOutput K ιK)
    (mapDmcOutput_trans CY hiY) (mapDmcOutput_trans CZ hiZ) p hp
  rw [funext (mapDmcOutput_mutualInfo CY hiY), funext (mapDmcOutput_mutualInfo CZ hiZ),
    funext (mapDmcOutput_mutualInfo G hiG), funext (mapDmcOutput_mutualInfo K hiK)] at h
  exact h

/-- **Theorem 2, operational specialization to `F_{G, K, λ}` (`eq:fgk_lam_converse`):**
For any binary-input DMBC `W : BroadcastChannel Bool Y Z`, `λ ∈ [0, 1]`, and finite auxiliary
channels `chG chK : DMC Bool Ω` (represented by `νG νK : BlackwellMeasure 1`) with embeddings
`ιY : Y → Ω` and `ιZ : Z → Ω`, every `(R₁, R₂) ∈ bcCapacityRegion W` satisfies
`R₁ + R₂ ≤ sup_{p ∈ Δ(BoolVec 1)} funcFGKlam IY IZ lam νG νK p`. -/
theorem fgk_lam_operational_converse {Y Z Ω : Type*}
    [Fintype Y] [Fintype Z] [Fintype Ω]
    (W : BroadcastChannel Bool Y Z)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ιY : Y → Ω) (hιY : Function.Injective ιY)
    (ιZ : Z → Ω) (hιZ : Function.Injective ιZ)
    (chY chZ chG chK : DMC Bool Ω)
    (hY : ∀ x y, chY.trans x (ιY y) = (Known.Operational.marginalFst W).trans x y)
    (hZ : ∀ x z, chZ.trans x (ιZ z) = (Known.Operational.marginalSnd W).trans x z)
    (νG νK : BlackwellMeasure 1)
    (hG : ∀ p : ProbDist (BoolVec 1), chG.mutualInfo (p.map (fun v => v 0)) = blackwellMI νG p)
    (hK : ∀ p : ProbDist (BoolVec 1), chK.mutualInfo (p.map (fun v => v 0)) = blackwellMI νK p)
    (p : ℝ × ℝ) (hp : p ∈ bcCapacityRegion W) :
    p.1 + p.2 ≤
      sSup (Set.range (funcFGKlam
        (fun q : ProbDist (BoolVec 1) => chY.mutualInfo (q.map (fun v => v 0)))
        (fun q : ProbDist (BoolVec 1) => chZ.mutualInfo (q.map (fun v => v 0)))
        lam νG νK)) := by
  let e : Bool ≃ BoolVec 1 :=
    { toFun := fun b _ => b, invFun := fun v => v 0,
      left_inv := fun _ => rfl, right_inv := fun v => funext fun i => by fin_cases i; rfl }
  have hG' : (fun q : ProbDist (BoolVec 1) => chG.mutualInfo (q.map e.symm)) = blackwellMI νG :=
    funext hG
  have hK' : (fun q : ProbDist (BoolVec 1) => chK.mutualInfo (q.map e.symm)) = blackwellMI νK :=
    funext hK
  let F := finiteFGKLam chY.mutualInfo chZ.mutualInfo chG.mutualInfo chK.mutualInfo lam
  let F' := funcFGKlam
    (fun q : ProbDist (BoolVec 1) => chY.mutualInfo (q.map (fun v => v 0)))
    (fun q : ProbDist (BoolVec 1) => chZ.mutualInfo (q.map (fun v => v 0))) lam νG νK
  have hobj (q : ProbDist (BoolVec 1)) : F' q = F (q.map e.symm) := by
    change finiteFGKLam (fun p => chY.mutualInfo (p.map e.symm)) (fun p => chZ.mutualInfo (p.map e.symm))
      (blackwellMI νG) (blackwellMI νK) lam q = _
    rw [← hG', ← hK']
    have houter (a b : ProbDist Bool → ℝ) :
        concaveEnv (fun p => ((1 - lam) / 2) * (a (p.map e.symm) - b (p.map e.symm)) +
          concaveEnv (fun r => b (r.map e.symm) - a (r.map e.symm)) p) q =
        concaveEnv (fun p => ((1 - lam) / 2) * (a p - b p) + concaveEnv (fun r => b r - a r) p)
          (q.map e.symm) := by
      have hinner (p : ProbDist (BoolVec 1)) :=
        concaveEnv_map_equiv e.symm (fun r => b r - a r) p
      simp_rw [hinner]
      exact concaveEnv_map_equiv e.symm
        (fun p => ((1 - lam) / 2) * (a p - b p) + concaveEnv (fun r => b r - a r) p) q
    unfold F finiteFGKLam
    rw [houter chY.mutualInfo chG.mutualInfo, houter chZ.mutualInfo chK.mutualInfo]
    rw [concaveEnv_map_equiv e.symm
      (fun p => ((1 - lam) / 2) * chK.mutualInfo p - ((1 + lam) / 2) * chG.mutualInfo p),
        concaveEnv_map_equiv e.symm
      (fun p => ((1 - lam) / 2) * chG.mutualInfo p - ((1 + lam) / 2) * chK.mutualInfo p)]
  have hrange : Set.range F' = Set.range F := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.map e.symm, (hobj q).symm⟩
    · rintro ⟨q, rfl⟩
      refine ⟨q.map e, ?_⟩
      rw [hobj, Bridge.map_comp_eq]
      have he : (e.symm : BoolVec 1 → Bool) ∘ (e : Bool → BoolVec 1) = id :=
        funext e.symm_apply_apply
      rw [he, Known.Certificates.BroadcastChannel.map_id_eq]
  change p.1 + p.2 ≤ sSup (Set.range F')
  rw [hrange]
  exact fgk_lam_finite_operational_converse W h0 h1 ιY hιY ιZ hιZ chY chZ chG chK hY hZ p hp

/-- **Theorem 3(c), operational BSSC sum-capacity upper bound by `F_{G, \bar G, λ}(U_2)`:**
For any `λ ∈ [0, 1]` and any finite mirror auxiliary pair `(chG, chK)` represented by `(νG, νK)`
with `I_K(p) = I_G(\bar p)`, the operational BSSC sum capacity satisfies
`bsscSumCapacity ≤ funcFGKlam IY_bssc IZ_bssc lam νG νK ProbDist.uniform`. -/
theorem bsscSumCapacity_le_funcFGKlam_uniform {Ω : Type*} [Fintype Ω]
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ιY : Bool → Ω) (hιY : Function.Injective ιY)
    (ιZ : Bool → Ω) (hιZ : Function.Injective ιZ)
    (chY chZ chG chK : DMC Bool Ω)
    (hY : ∀ x y, chY.trans x (ιY y) = (Known.Operational.marginalFst InfoTheory.binarySkewSymmetricBC).trans x y)
    (hZ : ∀ x z, chZ.trans x (ιZ z) = (Known.Operational.marginalSnd InfoTheory.binarySkewSymmetricBC).trans x z)
    (νG νK : BlackwellMeasure 1)
    (hG : ∀ p : ProbDist (BoolVec 1), chG.mutualInfo (p.map (fun v => v 0)) = blackwellMI νG p)
    (hK : ∀ p : ProbDist (BoolVec 1), chK.mutualInfo (p.map (fun v => v 0)) = blackwellMI νK p)
    (hskew : ∀ p : ProbDist (BoolVec 1),
      chZ.mutualInfo (p.map (fun v => v 0)) = chY.mutualInfo ((p.map (fun x i => !(x i))).map (fun v => v 0)))
    (hmirror : ∀ p : ProbDist (BoolVec 1), blackwellMI νK p = blackwellMI νG (p.map (fun x i => !(x i))))
    (hIY_conc : ∀ p₁ p₂ : ProbDist (BoolVec 1),
      (1 / 2 : ℝ) * chY.mutualInfo (p₁.map (fun v => v 0)) + (1 / 2 : ℝ) * chY.mutualInfo (p₂.map (fun v => v 0)) ≤
      chY.mutualInfo ((ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p₁ p₂).map (fun v => v 0)))
    (hIZ_conc : ∀ p₁ p₂ : ProbDist (BoolVec 1),
      (1 / 2 : ℝ) * chZ.mutualInfo (p₁.map (fun v => v 0)) + (1 / 2 : ℝ) * chZ.mutualInfo (p₂.map (fun v => v 0)) ≤
      chZ.mutualInfo ((ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p₁ p₂).map (fun v => v 0))) :
    Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤
      funcFGKlam
        (fun q : ProbDist (BoolVec 1) => chY.mutualInfo (q.map (fun v => v 0)))
        (fun q : ProbDist (BoolVec 1) => chZ.mutualInfo (q.map (fun v => v 0)))
        lam νG νK ProbDist.uniform := by
  set IY := fun q : ProbDist (BoolVec 1) => chY.mutualInfo (q.map (fun v => v 0))
  set IZ := fun q : ProbDist (BoolVec 1) => chZ.mutualInfo (q.map (fun v => v 0))
  have hbdd : ∀ (c : DMC Bool Ω),
      BddAbove (Set.range (fun q : ProbDist (BoolVec 1) => c.mutualInfo (q.map (fun v => v 0)))) ∧
      BddBelow (Set.range (fun q : ProbDist (BoolVec 1) => c.mutualInfo (q.map (fun v => v 0)))) := fun c => by
    refine ⟨⟨1, by
      rintro _ ⟨q, rfl⟩
      unfold DMC.mutualInfo mutualInfo
      have h1 : shannonEntropy (c.joint (q.map (fun v => v 0))).fst ≤ 1 := by
        have hle := Bridge.shannonEntropy_le_log2_card (c.joint (q.map (fun v => v 0))).fst
        simpa [Fintype.card_bool, log2, div_self (Real.log_pos one_lt_two).ne'] using hle
      have h2 : 0 ≤ condEntropy (c.joint (q.map (fun v => v 0))) := Bridge.condEntropy_nonneg _
      unfold condEntropy at h2; linarith⟩,
      ⟨0, by rintro _ ⟨q, rfl⟩; exact Bridge.mutualInfo_nonneg _⟩⟩
  unfold Problems.BinarySkewSymmetricBc.bsscSumCapacity
  refine csSup_le ⟨_, _, Known.Certificates.BroadcastChannel.martonInnerBound_subset_bcCapacityRegion' _
    BsscRtdMartonPoint.rtd_mem_martonInnerBound, rfl⟩ ?_
  rintro s ⟨p, hp, rfl⟩
  have hConverse := fgk_lam_operational_converse InfoTheory.binarySkewSymmetricBC
    h0 h1 ιY hιY ιZ hιZ chY chZ chG chK hY hZ νG νK hG hK p hp
  refine le_trans hConverse (csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_)
  rintro _ ⟨q, rfl⟩
  exact funcFGKlam_le_uniform_of_skew_mirror IY IZ (hbdd chY).1 (hbdd chY).2 (hbdd chZ).1 (hbdd chZ).2
    hIY_conc hIZ_conc hskew h0 h1 νG νK hmirror q

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flow_converse_operational,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flow_converse_finite_channels,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgk_lam_finite_operational_converse,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bcSumCapacity_le_finiteFGKLam,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgk_lam_operational_converse,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscSumCapacity_le_funcFGKlam_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
