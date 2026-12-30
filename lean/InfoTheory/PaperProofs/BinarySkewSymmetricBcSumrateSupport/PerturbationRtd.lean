import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationEnvelope

/-! # The actual two-point randomized-time-division value and its center slope -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc
open InfoTheory.Known.Operational (dmcPrecomp_joint_map)
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations (probDist_snd_eq_map)

/-- A two-point mixture of finite-law dual objectives is admissible in the
cited fixed-prior envelope, even if the two laws use different auxiliary spaces. -/
theorem rtd_two_point_le_martonPhi {X Y Z U V U' V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
    [Nonempty X] [Nonempty Y] [Nonempty Z] (T : BroadcastChannel X Y Z)
    (hAGN : AGNPriorEnvelope T) {α θ : ℝ} (hα : α ∈ Set.Icc 0 1) (hθ : θ ∈ Set.Icc 0 1)
    (P : ProbDist (U × V × X)) (Q : ProbDist (U' × V' × X)) :
    let p := P.map (fun t => t.2.2)
    let q := Q.map (fun t => t.2.2)
    broadcastOutputEntropy T α (Bridge.probMix θ hθ.1 hθ.2 p q) +
      θ * dualFuncG T α (fun _ => 0) P + (1 - θ) * dualFuncG T α (fun _ => 0) Q ≤
        martonPhi T α := by
  intro p q
  let r := Bridge.probMix θ hθ.1 hθ.2 p q
  let w : Fin 2 → ℝ := fun i => if i = 0 then θ else 1 - θ
  let law : Fin 2 → ProbDist X := fun i => if i = 0 then p else q
  have hBdd : BddAbove (Set.range (dualFuncAtPrior T α)) := by
    refine ⟨dualFuncB T α (fun _ => 0), ?_⟩
    rintro _ ⟨s, rfl⟩
    exact dualFuncAtPrior_le_dualFuncB T hα.1 hα.2 s
  have hw₀ (i : Fin 2) : 0 ≤ w i := by
    unfold w
    split_ifs
    · exact hθ.1
    · exact sub_nonneg.mpr hθ.2
  have hw₁ : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_two]
  have hMean (x : X) : ∑ i, w i * (law i).pmf x = r.pmf x := by
    simp [w, law, r, Bridge.probMix, Fin.sum_univ_two]
  have hMix := convexComb_le_concaveEnv hBdd r w law hw₀ hw₁ hMean
  simp [Fin.sum_univ_two, w, law] at hMix
  have hP : dualFuncG T α (fun _ => 0) P ≤ dualFuncAtPrior T α p :=
    dualFuncG_le_dualFuncAtPrior T hα.1 hα.2 P
  have hQ : dualFuncG T α (fun _ => 0) Q ≤ dualFuncAtPrior T α q :=
    dualFuncG_le_dualFuncAtPrior T hα.1 hα.2 Q
  change broadcastOutputEntropy T α r + _ + _ ≤ _
  linarith only [(hAGN.prior_maximum hα).2 (Set.mem_range_self r), hMix,
    mul_le_mul_of_nonneg_left hP hθ.1, mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hθ.2)]

/-- The entropy weighting in the tilted objective affects only its two
output entropy terms. -/
theorem dualFuncG_zero_weight_difference {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α β : ℝ) (P : ProbDist (U × V × X)) :
    let J := bcDualJoint T P
    dualFuncG T α (fun _ => 0) P = dualFuncG T β (fun _ => 0) P +
      (α - β) * (shannonEntropy (J.map (fun j => j.2.2)) -
        shannonEntropy (J.map (fun j => j.2.1))) := by
  unfold dualFuncG
  dsimp only
  ring

/-- The prior of the printed two-point mixture at weight `θ`. -/
noncomputable def bsscRtdPrior (θ : ℝ) : ℝ :=
  let q := q_a (1 / 2)
  (1 - q) + θ * (2 * q - 1)

/-- The scalar weighted value of the two printed branch priors, expressed
with the receiver mutual information rather than output entropy. -/
noncomputable def bsscRtdWeightedValue (α θ : ℝ) : ℝ :=
  α * f_a (1 / 2) (bsscRtdPrior θ) + (1 - α) * f_a (1 / 2) (1 - bsscRtdPrior θ) +
    ((1 - α) * θ + α * (1 - θ)) * D_a (1 / 2) (q_a (1 / 2))

private lemma bsscRtdPrior_half : bsscRtdPrior (1 / 2) = 1 / 2 := by
  unfold bsscRtdPrior
  ring

/-- The half-mixture has the same value at every weight. -/
theorem bsscRtdWeightedValue_half (α : ℝ) :
    bsscRtdWeightedValue α (1 / 2) = binaryEntropy (1 / 4) + bsscOneLetterDualBranch (q_a (1 / 2)) := by
  unfold bsscRtdWeightedValue
  rw [bsscRtdPrior_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [show α * f_a (1 / 2) (1 / 2) + (1 - α) * f_a (1 / 2) (1 / 2) +
      ((1 - α) * (1 / 2) + α * (1 / 2)) * D_a (1 / 2) (q_a (1 / 2)) =
      f_a (1 / 2) (1 / 2) + (1 / 2) * D_a (1 / 2) (q_a (1 / 2)) by ring,
    bssc_rtd_formula]
  unfold bsscOneLetterDualBranch
  ring

/-- The exact derivative of the weighted RTD value in the mixture weight. -/
theorem hasDerivAt_bsscRtdWeightedValue_half (α : ℝ) :
    HasDerivAt (bsscRtdWeightedValue α)
      ((α - 1 / 2) * ((2 * q_a (1 / 2) - 1) * deriv (D_a (1 / 2)) (1 / 2) -
        2 * D_a (1 / 2) (q_a (1 / 2)))) (1 / 2) := by
  let q := q_a (1 / 2)
  let c := (1 / 2 : ℝ) * log2 3 - 1
  have hlin : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t) (1 / 2) (1 / 2) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (1 / 2)
  have hlog : HasDerivAt binaryEntropy (log2 3) (1 / 4) := by
    convert hasDerivAt_binaryEntropy (x := 1 / 4) (by norm_num) (by norm_num) using 1 <;> norm_num
  have hscaled : HasDerivAt (fun t : ℝ => binaryEntropy ((1 / 2) * t))
      (log2 3 * (1 / 2)) (1 / 2) := by
    exact hlog.comp_of_eq (1 / 2) hlin (by norm_num)
  have hf : HasDerivAt (f_a (1 / 2)) c (1 / 2) := by
    have h := hscaled.sub ((hasDerivAt_id (1 / 2 : ℝ)).mul_const (binaryEntropy (1 / 2)))
    convert h using 1
    · funext t
      rfl
    · change c = log2 3 * (1 / 2) - 1 * binaryEntropy (1 / 2)
      rw [Known.binaryEntropy_half]
      dsimp [c]
      ring
  have hflip : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 / 2) := by
    have h := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 / 2 : ℝ))
    change HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) (1 / 2) at h
    simpa only [zero_sub] using h
  have hD : deriv (D_a (1 / 2)) (1 / 2) = 2 * c := by
    have h : HasDerivAt (D_a (1 / 2)) (c - c * (-1)) (1 / 2) :=
      hf.sub (hf.comp_of_eq (1 / 2) hflip (by norm_num))
    rw [h.deriv]
    ring
  have hp : HasDerivAt bsscRtdPrior (2 * q - 1) (1 / 2) := by
    change HasDerivAt (fun t : ℝ => (1 - q) + t * (2 * q - 1)) _ _
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (1 / 2 : ℝ)).mul_const (2 * q - 1)).const_add (1 - q))
  have hp' : HasDerivAt (fun t => 1 - bsscRtdPrior t) (-(2 * q - 1)) (1 / 2) := by
    have h := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub hp
    change HasDerivAt (fun t => 1 - bsscRtdPrior t) (0 - (2 * q - 1)) (1 / 2) at h
    simpa only [zero_sub] using h
  have hY := (hf.comp_of_eq (1 / 2) hp bsscRtdPrior_half.symm).const_mul α
  have hZ := (hf.comp_of_eq (1 / 2) hp' (by rw [bsscRtdPrior_half]; norm_num)).const_mul (1 - α)
  have hC : HasDerivAt (fun t : ℝ => ((1 - α) * t + α * (1 - t)) * D_a (1 / 2) q)
      ((1 - 2 * α) * D_a (1 / 2) q) (1 / 2) := by
    have h := (((hasDerivAt_id (1 / 2 : ℝ)).const_mul (1 - α)).add (hflip.const_mul α)).mul_const
      (D_a (1 / 2) q)
    convert h using 1
    · rfl
    · ring
  rw [hD]
  convert (hY.add hZ).add hC using 1
  · rfl
  · change _ = α * (c * (2 * q - 1)) + (1 - α) * (c * -(2 * q - 1)) +
      (1 - 2 * α) * D_a (1 / 2) q
    dsimp [q]
    ring

private lemma binaryEntropy_eq_entropy_false (Q : ProbDist Bool) :
    shannonEntropy Q = binaryEntropy (Q.pmf false) := by
  have h := Q.sum_one
  rw [Fintype.sum_bool] at h
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool, show Q.pmf true = 1 - Q.pmf false by linarith, add_comm]

private lemma binaryEntropy_eq_entropy_true (Q : ProbDist Bool) :
    shannonEntropy Q = binaryEntropy (Q.pmf true) := by
  have h := Q.sum_one
  rw [Fintype.sum_bool] at h
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool, show Q.pmf false = 1 - Q.pmf true by linarith]

private lemma bssc_output_entropies (p : ProbDist Bool) :
    shannonEntropy ((binarySkewSymmetricBC.joint p).snd.map Prod.fst) =
      binaryEntropy (p.pmf true / 2) ∧
    shannonEntropy ((binarySkewSymmetricBC.joint p).snd.map Prod.snd) =
      binaryEntropy ((1 - p.pmf true) / 2) := by
  have h := p.sum_one
  rw [Fintype.sum_bool] at h
  constructor
  · rw [binaryEntropy_eq_entropy_true]
    congr 1
    simp only [ProbDist.map, ProbDist.snd, DMC.joint, binarySkewSymmetricBC,
      Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num <;> ring
  · rw [binaryEntropy_eq_entropy_false]
    congr 1
    simp only [ProbDist.map, ProbDist.snd, DMC.joint, binarySkewSymmetricBC,
      Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
    linarith

private lemma dualOutput_eq_priorOutput {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) :
    (bcDualJoint T P).snd = (T.joint (P.map (fun t => t.2.2))).snd := by
  let f : U × V × X → X := fun t => t.2.2
  have h := congrArg (fun Q : ProbDist (X × (Y × Z)) => Q.map Prod.snd)
    (dmcPrecomp_joint_map T f P)
  rw [Bridge.map_comp_eq, show (dmcPrecomp T f).joint P = bcDualJoint T P from rfl] at h
  change (bcDualJoint T P).map Prod.snd = _ at h
  simpa only [probDist_snd_eq_map] using h

private lemma map_encoded_preserves_x {X U V : Type*} [Fintype X] [Fintype U] [Fintype V]
    (p : ProbDist X) (u : X → U) (v : X → V) :
    (p.map (fun x => (u x, v x, x))).map (fun t => t.2.2) = p := by
  rw [Bridge.map_comp_eq]
  classical
  refine probDist_eq_of_pmf_eq fun x => ?_
  simp [ProbDist.map, Function.comp_def]

private lemma bsscDualOutputEntropies_of_prior {U V : Type*} [Fintype U] [Fintype V]
    (P : ProbDist (U × V × Bool)) (p : ProbDist Bool) (hp : P.map (fun t => t.2.2) = p) :
    shannonEntropy ((bcDualJoint binarySkewSymmetricBC P).map (fun j => j.2.1)) =
      binaryEntropy (p.pmf true / 2) ∧
    shannonEntropy ((bcDualJoint binarySkewSymmetricBC P).map (fun j => j.2.2)) =
      binaryEntropy ((1 - p.pmf true) / 2) := by
  have hOut : (bcDualJoint binarySkewSymmetricBC P).snd = (binarySkewSymmetricBC.joint p).snd := by
    rw [dualOutput_eq_priorOutput, hp]
  have hY : (bcDualJoint binarySkewSymmetricBC P).map (fun j => j.2.1) =
      ((binarySkewSymmetricBC.joint p).snd).map Prod.fst := by
    rw [← hOut, probDist_snd_eq_map, Bridge.map_comp_eq]
    rfl
  have hZ : (bcDualJoint binarySkewSymmetricBC P).map (fun j => j.2.2) =
      ((binarySkewSymmetricBC.joint p).snd).map Prod.snd := by
    rw [← hOut, probDist_snd_eq_map, Bridge.map_comp_eq]
    rfl
  rw [hY, hZ]
  exact bssc_output_entropies p

private lemma bsscG_branchY_any_weight {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (α : ℝ) :
    dualFuncG binarySkewSymmetricBC α (fun _ => 0)
      ((ProbDist.bernoulli q h₀ h₁).map (fun x => (x, (), x))) =
      (1 - α) * (binaryEntropy (q / 2) - binaryEntropy ((1 - q) / 2)) - q := by
  let p := ProbDist.bernoulli q h₀ h₁
  let P := p.map (fun x => (x, (), x))
  have h := dualFuncG_zero_weight_difference binarySkewSymmetricBC α (1 / 2) P
  dsimp only at h
  obtain ⟨hY, hZ⟩ := bsscDualOutputEntropies_of_prior P p (map_encoded_preserves_x p id (fun _ => ()))
  rw [hY, hZ] at h
  have hHalf := bssc_dual_branch_eval h₀ h₁
  change dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) P = _ at hHalf
  rw [hHalf] at h
  change dualFuncG binarySkewSymmetricBC α (fun _ => 0) P = _
  rw [h]
  change _ + (α - 1 / 2) * (binaryEntropy ((1 - q) / 2) - binaryEntropy (q / 2)) = _
  ring

private lemma bsscG_branchZ_any_weight {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (α : ℝ) :
    dualFuncG binarySkewSymmetricBC α (fun _ => 0)
      ((ProbDist.bernoulli q h₀ h₁).map (fun x => ((), x, x))) =
      α * (binaryEntropy ((1 - q) / 2) - binaryEntropy (q / 2)) - (1 - q) := by
  let p := ProbDist.bernoulli q h₀ h₁
  let P := p.map (fun x => ((), x, x))
  have h := dualFuncG_zero_weight_difference binarySkewSymmetricBC α (1 / 2) P
  dsimp only at h
  obtain ⟨hY, hZ⟩ := bsscDualOutputEntropies_of_prior P p (map_encoded_preserves_x p (fun _ => ()) id)
  rw [hY, hZ] at h
  have hHalf := bssc_dual_branch_snd_eval h₀ h₁
  change dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) P = _ at hHalf
  rw [hHalf] at h
  change dualFuncG binarySkewSymmetricBC α (fun _ => 0) P = _
  rw [h]
  change _ + (α - 1 / 2) * (binaryEntropy ((1 - q) / 2) - binaryEntropy (q / 2)) = _
  ring

/-- Realization of the scalar RTD value in the actual weighted Marton problem. -/
theorem bsscRtdWeightedValue_le_martonPhi
    (hAGN : AGNPriorEnvelope binarySkewSymmetricBC)
    {α θ : ℝ} (hα : α ∈ Set.Icc 0 1) (hθ : θ ∈ Set.Icc 0 1) :
    bsscRtdWeightedValue α θ ≤ martonPhi binarySkewSymmetricBC α := by
  let q := q_a (1 / 2)
  obtain ⟨hq, _, _⟩ := D_a_unique_max (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h₀ : 0 ≤ q := hq.1.le
  have h₁ : q ≤ 1 := by linarith [hq.2]
  let p := ProbDist.bernoulli q h₀ h₁
  let p' := ProbDist.bernoulli (1 - q) (by linarith) (by linarith)
  let P := p.map (fun x => (x, (), x))
  let Q := p'.map (fun x => ((), x, x))
  have hBound := rtd_two_point_le_martonPhi binarySkewSymmetricBC hAGN hα hθ P Q
  dsimp only at hBound
  rw [show P.map (fun t => t.2.2) = p from map_encoded_preserves_x p id (fun _ => ()),
    show Q.map (fun t => t.2.2) = p' from map_encoded_preserves_x p' (fun _ => ()) id] at hBound
  have hPrior : (Bridge.probMix θ hθ.1 hθ.2 p p').pmf true = bsscRtdPrior θ := by
    simp [Bridge.probMix, p, p', ProbDist.bernoulli, bsscRtdPrior, q] <;> ring
  obtain ⟨hY, hZ⟩ := bssc_output_entropies (Bridge.probMix θ hθ.1 hθ.2 p p')
  unfold broadcastOutputEntropy at hBound
  rw [hY, hZ, hPrior, bsscG_branchY_any_weight h₀ h₁,
    bsscG_branchZ_any_weight (q := 1 - q) (by linarith) (by linarith), sub_sub_cancel] at hBound
  unfold bsscRtdWeightedValue D_a f_a
  rw [Known.binaryEntropy_half]
  simp only [mul_one]
  simp only [show ∀ x : ℝ, (1 / 2) * x = x / 2 by intro x; ring]
  dsimp only [q, bsscRtdPrior] at hBound ⊢
  linarith only [hBound]

/-- The BSSC weighted objective has its unique minimum at weight one half. -/
theorem bssc_martonPhi_half_unique_min
    (hAGN : AGNPriorEnvelope binarySkewSymmetricBC) (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, α ≠ 1 / 2 →
      martonPhi binarySkewSymmetricBC (1 / 2) < martonPhi binarySkewSymmetricBC α := by
  have hα : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, hDual, _, _⟩ := bssc_dualFuncB_value_and_unique hGJNW
  have hUpper : martonPhi binarySkewSymmetricBC (1 / 2) ≤
      binaryEntropy (1 / 4) + bsscOneLetterDualBranch (q_a (1 / 2)) := by
    obtain ⟨p, hp⟩ := (hAGN.prior_maximum hα).1
    rw [← hp]
    have hA : broadcastOutputEntropy binarySkewSymmetricBC (1 / 2) p ≤ binaryEntropy (1 / 4) := by
      obtain ⟨hY, hZ⟩ := bssc_output_entropies p
      unfold broadcastOutputEntropy
      rw [hY, hZ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have hpmf : p.pmf true ≤ 1 := pmf_le_one p true
      have h₁ : p.pmf true / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [p.nonneg true], by linarith⟩
      have h₂ : (1 - p.pmf true) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [p.nonneg true]⟩
      have hC := (concaveOn_binaryEntropy).2 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at hC
      rwa [show (1 / 2 : ℝ) * (p.pmf true / 2) + 1 / 2 * ((1 - p.pmf true) / 2) = 1 / 4 by ring] at hC
    have hC := concaveEnv_le_const (dualFuncAtPrior_le_dualFuncB binarySkewSymmetricBC hα.1 hα.2) p
    rw [hDual] at hC
    linarith only [hA, hC]
  apply weighted_minimum_strict_of_nonstationary_scheme (scheme := bsscRtdWeightedValue)
  · exact fun α hα θ hθ => bsscRtdWeightedValue_le_martonPhi hAGN hα hθ
  · intro α _
    rw [bsscRtdWeightedValue_half]
    exact le_antisymm (by simpa only [bsscRtdWeightedValue_half] using
      (bsscRtdWeightedValue_le_martonPhi hAGN hα hα)) hUpper
  · intro α _ hNe
    refine ⟨_, mul_ne_zero (sub_ne_zero.mpr hNe) ?_, hasDerivAt_bsscRtdWeightedValue_half α⟩
    exact (bssc_alpha_half_deriv_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).ne'

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.rtd_two_point_le_martonPhi,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_zero_weight_difference,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscRtdWeightedValue_half,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_bsscRtdWeightedValue_half,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscRtdWeightedValue_le_martonPhi,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_martonPhi_half_unique_min] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
