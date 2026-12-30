import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowObjective
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowSinks
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowJointSink
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowEdge

/-! # The blocklength-dependent flow inequality for a fixed broadcast encoder -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- Helper: `flowObjective fp ch` is bounded above on `ProbDist X`. -/
lemma flowObjective_bddAbove {X Ω V : Type*} [Fintype X] [Fintype Ω] [Fintype V] [DecidableEq V]
    {uY uZ : V} (fp : FlowParams V uY uZ) (ch : V → DMC X Ω) :
    BddAbove (Set.range (flowObjective fp ch)) := by
  have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : V) (q : ProbDist X), |(ch u).mutualInfo q| ≤ M := by
    refine ⟨max 0 (log2 (Fintype.card Ω)), le_max_left _ _, fun u q => ?_⟩
    have hnn : 0 ≤ (ch u).mutualInfo q := Bridge.mutualInfo_nonneg _
    rw [abs_of_nonneg hnn]
    by_cases hne : Nonempty Ω
    · have h1 : shannonEntropy ((ch u).joint q).snd ≤ log2 (Fintype.card Ω) := Bridge.shannonEntropy_le_log2_card _
      have h2 := Known.shannonEntropy_fst_le ((ch u).joint q)
      unfold DMC.mutualInfo mutualInfo
      linarith [le_max_right (0 : ℝ) (log2 (Fintype.card Ω))]
    · haveI : IsEmpty Ω := not_nonempty_iff.mp hne
      exfalso; have hs := ((ch u).joint q).sum_one; simp at hs
  obtain ⟨M, hM0, hM⟩ := hB
  refine ⟨(∑ u : V, fp.mu u * M) + ∑ r : Fin 2, ∑ u : V, ∑ v : V,
    ((|fp.g r u v + fp.s r u v| + |fp.t r u v - fp.g r u v| +
      2 * |fp.f r u v - fp.g r u v| + |fp.f r u v - fp.t r u v| + |fp.f r u v + fp.s r u v|) * M), ?_⟩
  rintro _ ⟨pX, rfl⟩
  unfold flowObjective
  refine add_le_add (Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hM u pX)) (fp.mu_nonneg u)) ?_
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have hin : ∀ q : ProbDist X,
      (fp.f r u v - fp.t r u v) * (ch v).mutualInfo q - (fp.f r u v + fp.s r u v) * (ch u).mutualInfo q ≤
      (|fp.f r u v - fp.t r u v| + |fp.f r u v + fp.s r u v|) * M := fun q => by
    have h1 : (fp.f r u v - fp.t r u v) * (ch v).mutualInfo q ≤ |fp.f r u v - fp.t r u v| * M :=
      calc _ ≤ |(fp.f r u v - fp.t r u v) * (ch v).mutualInfo q| := le_abs_self _
        _ = |fp.f r u v - fp.t r u v| * |(ch v).mutualInfo q| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hM v q) (abs_nonneg _)
    have h2 : -(fp.f r u v + fp.s r u v) * (ch u).mutualInfo q ≤ |fp.f r u v + fp.s r u v| * M :=
      calc _ ≤ |-(fp.f r u v + fp.s r u v) * (ch u).mutualInfo q| := le_abs_self _
        _ = |fp.f r u v + fp.s r u v| * |(ch u).mutualInfo q| := by rw [abs_mul, abs_neg]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hM u q) (abs_nonneg _)
    linarith
  have hout : ∀ q : ProbDist X,
      (fp.f r u v - fp.g r u v) * ((ch u).mutualInfo q - (ch v).mutualInfo q) +
      concaveEnv (fun r' => (fp.f r u v - fp.t r u v) * (ch v).mutualInfo r' -
        (fp.f r u v + fp.s r u v) * (ch u).mutualInfo r') q ≤
      (2 * |fp.f r u v - fp.g r u v| + |fp.f r u v - fp.t r u v| + |fp.f r u v + fp.s r u v|) * M := fun q => by
    have h1 : (fp.f r u v - fp.g r u v) * ((ch u).mutualInfo q - (ch v).mutualInfo q) ≤
        2 * |fp.f r u v - fp.g r u v| * M :=
      calc _ ≤ |(fp.f r u v - fp.g r u v) * ((ch u).mutualInfo q - (ch v).mutualInfo q)| := le_abs_self _
        _ = |fp.f r u v - fp.g r u v| * |(ch u).mutualInfo q - (ch v).mutualInfo q| := abs_mul _ _
        _ ≤ |fp.f r u v - fp.g r u v| * (|(ch u).mutualInfo q| + |(ch v).mutualInfo q|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ ≤ |fp.f r u v - fp.g r u v| * (M + M) := mul_le_mul_of_nonneg_left (by linarith [hM u q, hM v q]) (abs_nonneg _)
        _ = 2 * |fp.f r u v - fp.g r u v| * M := by ring
    have h2 := concaveEnv_le_const hin q
    linarith
  have hc := concaveEnv_le_const hout pX
  have h1 : (fp.g r u v + fp.s r u v) * (ch u).mutualInfo pX ≤ |fp.g r u v + fp.s r u v| * M :=
    calc _ ≤ |(fp.g r u v + fp.s r u v) * (ch u).mutualInfo pX| := le_abs_self _
      _ = |fp.g r u v + fp.s r u v| * |(ch u).mutualInfo pX| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM u pX) (abs_nonneg _)
  have h2 : (fp.t r u v - fp.g r u v) * (ch v).mutualInfo pX ≤ |fp.t r u v - fp.g r u v| * M :=
    calc _ ≤ |(fp.t r u v - fp.g r u v) * (ch v).mutualInfo pX| := le_abs_self _
      _ = |fp.t r u v - fp.g r u v| * |(ch v).mutualInfo pX| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM v pX) (abs_nonneg _)
  linarith

/-- **Theorem 2, complete `n`-letter operational flow bound (`eq:flow_bound` before Fano):**
For any valid `FlowParams`, finite DMC family `ch : V → DMC X Ω`, and broadcast encoder `enc`,
`I(M₁; Y^n) + I(M₂; Z^n) ≤ ∑_{i=1}^n flowObjective fp ch (P_{X_i})`. -/
theorem flow_nletter_operational_bound {X Ω V : Type*}
    [Fintype X] [Fintype Ω] [Fintype V] [DecidableEq V] {uY uZ : V}
    (fp : FlowParams V uY uZ) (ch : V → DMC X Ω)
    {M₁ M₂ n : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc : Fin M₁ → Fin M₂ → Fin n → X) :
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
    let Q : V → ProbDist ((Fin M₁ × Fin M₂) × (Fin n → Ω)) := fun u =>
      (Bridge.dmcPrecomp ((ch u).power n) (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform
    mutualInfo ((Q uY).map (fun p => (p.1.1, p.2))) +
    mutualInfo ((Q uZ).map (fun p => (p.1.2, p.2))) ≤
      ∑ i : Fin n, flowObjective fp ch (ProbDist.uniform.map (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2 i)) := by
  classical
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  intro Q
  let pX : Fin n → ProbDist X := fun i => ProbDist.uniform.map (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2 i)
  let IM : Fin 2 → V → ℝ := fun r u =>
    if r = 0 then mutualInfo ((Q u).map (fun p => (p.1.1, p.2)))
    else mutualInfo ((Q u).map (fun p => (p.1.2, p.2)))
  let Sigma : V → ℝ := fun u => seqTotalCorr ((Q u).map Prod.snd)
  let sinkSum : V → ℝ := fun u => ∑ i : Fin n, (ch u).mutualInfo (pX i)
  -- For each pair (u, v), form the conditionally independent product channel chUV and joint P_uv
  let chUV : V → V → DMC X (Ω × Ω) := fun u v =>
    { trans := fun x ab => (ch u).trans x ab.1 * (ch v).trans x ab.2
      nonneg := fun x ab => mul_nonneg ((ch u).nonneg x ab.1) ((ch v).nonneg x ab.2)
      sum_one := fun x => by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (ch v).sum_one x, mul_one, (ch u).sum_one x] }
  let Puv : V → V → ProbDist ((Fin M₁ × Fin M₂) × (Fin n → Ω) × (Fin n → Ω)) := fun u v =>
    ((Bridge.dmcPrecomp ((chUV u v).power n)
      (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform).map
      (fun p => (p.1, fun i => (p.2 i).1, fun i => (p.2 i).2))
  -- Exact PMF of Puv u v
  have hPuv_pmf : ∀ u v m u_vec v_vec,
      (Puv u v).pmf (m, u_vec, v_vec) =
        (ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)).pmf m *
        (∏ j : Fin n, (ch u).trans (enc m.1 m.2 j) (u_vec j)) *
        (∏ j : Fin n, (ch v).trans (enc m.1 m.2 j) (v_vec j)) := by
    intro u v m u_vec v_vec
    let e : ((Fin M₁ × Fin M₂) × (Fin n → Ω × Ω)) ≃ ((Fin M₁ × Fin M₂) × (Fin n → Ω) × (Fin n → Ω)) :=
      { toFun := fun p => (p.1, fun i => (p.2 i).1, fun i => (p.2 i).2)
        invFun := fun p => (p.1, fun i => (p.2.1 i, p.2.2 i))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    unfold Puv ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (e.symm (m, u_vec, v_vec))]
    · have he :
          ((e.symm (m, u_vec, v_vec)).1, fun i => ((e.symm (m, u_vec, v_vec)).2 i).1,
            fun i => ((e.symm (m, u_vec, v_vec)).2 i).2) = (m, u_vec, v_vec) :=
        e.apply_symm_apply _
      rw [if_pos he]
      simp only [DMC.joint, Bridge.dmcPrecomp, DMC.power, chUV, e, Equiv.coe_fn_symm_mk]
      rw [Finset.prod_mul_distrib]
      ring
    · intro p _ hp; rw [ite_eq_right]; intro heq; exact hp (e.injective (by simpa [e] using heq))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Marginals of Puv u v equal Q u and Q v
  have hPuv_fst : ∀ u v, (Puv u v).map (fun t => (t.1, t.2.1)) = Q u := by
    intro u v
    refine probDist_eq_of_pmf_eq fun ⟨⟨m₁, m₂⟩, uVec⟩ => ?_
    simp only [ProbDist.map, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m₁]
    · rw [Finset.sum_eq_single m₂]
      · rw [Finset.sum_eq_single uVec]
        · simp only [↓reduceIte, hPuv_pmf, ← Finset.mul_sum]
          rw [← Fintype.prod_sum (fun j o => (ch v).trans (enc m₁ m₂ j) o)]
          simp only [(ch v).sum_one, Finset.prod_const_one, mul_one]
          rfl
        · intro u' _ hu'; refine Finset.sum_eq_zero fun v' _ => by simp [Prod.mk.injEq, hu']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro m₂' _ hm₂; refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by simp [Prod.mk.injEq, hm₂]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro m₁' _ hm₁; refine Finset.sum_eq_zero fun m₂' _ => Finset.sum_eq_zero fun u' _ =>
        Finset.sum_eq_zero fun v' _ => by simp [Prod.mk.injEq, hm₁]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hPuv_snd : ∀ u v, (Puv u v).map (fun t => (t.1, t.2.2)) = Q v := by
    intro u v
    refine probDist_eq_of_pmf_eq fun ⟨⟨m₁, m₂⟩, vVec⟩ => ?_
    simp only [ProbDist.map, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m₁]
    · rw [Finset.sum_eq_single m₂]
      · rw [Finset.sum_comm]
        rw [Finset.sum_eq_single vVec]
        · simp only [↓reduceIte, hPuv_pmf]
          have hpull : ∀ u' : Fin n → Ω,
              (ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)).pmf (m₁, m₂) *
                (∏ j : Fin n, (ch u).trans (enc m₁ m₂ j) (u' j)) *
                (∏ j : Fin n, (ch v).trans (enc m₁ m₂ j) (vVec j)) =
              ((ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)).pmf (m₁, m₂) *
                (∏ j : Fin n, (ch v).trans (enc m₁ m₂ j) (vVec j))) *
                (∏ j : Fin n, (ch u).trans (enc m₁ m₂ j) (u' j)) := fun _ => by ring
          simp_rw [hpull, ← Finset.mul_sum]
          rw [← Fintype.prod_sum (fun j o => (ch u).trans (enc m₁ m₂ j) o)]
          simp only [(ch u).sum_one, Finset.prod_const_one, mul_one]
          rfl
        · intro v' _ hv'; refine Finset.sum_eq_zero fun u' _ => by simp [Prod.mk.injEq, hv']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro m₂' _ hm₂; refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => by simp [Prod.mk.injEq, hm₂]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro m₁' _ hm₁; refine Finset.sum_eq_zero fun m₂' _ => Finset.sum_eq_zero fun u' _ =>
        Finset.sum_eq_zero fun v' _ => by simp [Prod.mk.injEq, hm₁]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- For each r : Fin 2, u, v : V, bound the combined edge term by ∑ i, edge_obj(pX i)
  let edgeObj : Fin 2 → V → V → ProbDist X → ℝ := fun r u v q =>
    (fp.g r u v + fp.s r u v) * (ch u).mutualInfo q +
    (fp.t r u v - fp.g r u v) * (ch v).mutualInfo q +
    concaveEnv (fun q' => (fp.f r u v - fp.g r u v) * ((ch u).mutualInfo q' - (ch v).mutualInfo q') +
      concaveEnv (fun r' => (fp.f r u v - fp.t r u v) * (ch v).mutualInfo r' -
        (fp.f r u v + fp.s r u v) * (ch u).mutualInfo r') q') q
  -- Key per-edge bound combining Csiszár, forward, backward, and edge_concaveEnv_le:
  have hedge_all : ∀ (r : Fin 2) (u v : V),
      fp.f r u v * (IM r u - IM r v) - fp.g r u v * (Sigma v - Sigma u) +
      fp.s r u v * (IM r u + Sigma u) + fp.t r u v * (IM r v + Sigma v) ≤
      ∑ i : Fin n, edgeObj r u v (pX i) := by
    intro r u v
    -- Helper for any message projection proj : Fin M₁ × Fin M₂ → M
    have hproj : ∀ {m : ℕ} (proj : Fin M₁ × Fin M₂ → Fin m),
        let P_Muv : ProbDist (Fin m × (Fin n → Ω) × (Fin n → Ω)) :=
          (Puv u v).map (fun t => (proj t.1, t.2.1, t.2.2))
        fp.f r u v * (mutualInfo (P_Muv.map (fun t => (t.1, t.2.1))) -
                      mutualInfo (P_Muv.map (fun t => (t.1, t.2.2)))) -
        fp.g r u v * (seqTotalCorr (P_Muv.map (fun t => t.2.2)) -
                      seqTotalCorr (P_Muv.map (fun t => t.2.1))) +
        fp.s r u v * (mutualInfo (P_Muv.map (fun t => (t.1, t.2.1))) +
                      seqTotalCorr (P_Muv.map (fun t => t.2.1))) +
        fp.t r u v * (mutualInfo (P_Muv.map (fun t => (t.1, t.2.2))) +
                      seqTotalCorr (P_Muv.map (fun t => t.2.2))) ≤
        ∑ i : Fin n, edgeObj r u v (pX i) := by
      intro m proj P_Muv
      have hcs := csiszar_sum_identity P_Muv
      let P_UV := P_Muv.map (fun t => (t.2.1, t.2.2))
      have hhyb := hybrid_totalCorr_identity P_UV
      have hfst : P_UV.map Prod.fst = P_Muv.map (fun t => t.2.1) := by
        dsimp only [P_UV]
        rw [Bridge.map_comp_eq]
        rfl
      have hsnd : P_UV.map Prod.snd = P_Muv.map (fun t => t.2.2) := by
        dsimp only [P_UV]
        rw [Bridge.map_comp_eq]
        rfl
      have hhyb_sum : (∑ i : Fin n,
          (mutualInfo (P_UV.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))) -
           mutualInfo (P_UV.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))))) =
          ∑ i : Fin n,
          (mutualInfo (P_Muv.map (fun t => (hybridCtx i t.2.1 t.2.2, t.2.1 i))) -
           mutualInfo (P_Muv.map (fun t => (hybridCtx i t.2.1 t.2.2, t.2.2 i)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [P_UV]
        simp only [Bridge.map_comp_eq, Function.comp_def]
        congr 1
        · have h := Bridge.mutualInfo_swap
            (P_Muv.map (fun t => (t.2.1 i, hybridCtx i t.2.1 t.2.2)))
          simpa only [Bridge.map_comp_eq, Function.comp_def, Prod.swap] using h.symm
        · have h := Bridge.mutualInfo_swap
            (P_Muv.map (fun t => (t.2.2 i, hybridCtx i t.2.1 t.2.2)))
          simpa only [Bridge.map_comp_eq, Function.comp_def, Prod.swap] using h.symm
      rw [hfst, hsnd, hhyb_sum] at hhyb
      have hfwd := forward_edge_sink_le P_Muv
      have hbwd := backward_edge_sink_le P_Muv
      -- Now for each coordinate i : Fin n, apply edge_concaveEnv_le to P_i!
      have hcoord : ∀ i : Fin n,
          fp.f r u v * (condMutualInfo (P_Muv.map (fun t => (t.1, t.2.1 i, hybridCtx i t.2.1 t.2.2))) -
                        condMutualInfo (P_Muv.map (fun t => (t.1, t.2.2 i, hybridCtx i t.2.1 t.2.2)))) +
          fp.g r u v * (mutualInfo (P_Muv.map (fun t => (hybridCtx i t.2.1 t.2.2, t.2.1 i))) -
                        mutualInfo (P_Muv.map (fun t => (hybridCtx i t.2.1 t.2.2, t.2.2 i)))) +
          fp.s r u v * mutualInfo (P_Muv.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.1 i))) +
          fp.t r u v * mutualInfo (P_Muv.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.2 i))) ≤
          edgeObj r u v (pX i) := by
        intro i
        let P_i : ProbDist ((Fin n → Option (Ω ⊕ Ω)) × Fin m × X) :=
          (Puv u v).map (fun t => (hybridCtx i t.2.1 t.2.2, proj t.1, enc t.1.1 t.1.2 i))
        have hPi_X : P_i.map (fun a => a.2.2) = pX i := by
          rw [Bridge.map_comp_eq]
          refine probDist_eq_of_pmf_eq fun x => ?_
          simp only [ProbDist.map, pX, Function.comp_def]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fintype.sum_prod_type]
          by_cases hx : enc m.1 m.2 i = x
          · simp only [hx, ↓reduceIte, hPuv_pmf, ← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun j o => (ch v).trans (enc m.1 m.2 j) o)]
            simp only [(ch v).sum_one, Finset.prod_const_one, mul_one, ← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun j o => (ch u).trans (enc m.1 m.2 j) o)]
            simp only [(ch u).sum_one, Finset.prod_const_one, mul_one]
          · simp only [hx, ↓reduceIte]
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
        let J_U : ProbDist (((Fin n → Option (Ω ⊕ Ω)) × Fin m × X) × Ω) :=
          { pmf := fun z => P_i.pmf z.1 * (ch u).trans z.1.2.2 z.2
            nonneg := fun z => mul_nonneg (P_i.nonneg _) ((ch u).nonneg _ _)
            sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (ch u).sum_one, mul_one, P_i.sum_one] }
        let J_V : ProbDist (((Fin n → Option (Ω ⊕ Ω)) × Fin m × X) × Ω) :=
          { pmf := fun z => P_i.pmf z.1 * (ch v).trans z.1.2.2 z.2
            nonneg := fun z => mul_nonneg (P_i.nonneg _) ((ch v).nonneg _ _)
            sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (ch v).sum_one, mul_one, P_i.sum_one] }
        -- Key Markov property: J_U matches (Puv u v) projected to ((W_i, Fin m, X_i), U_i)
        have hJU_eq : J_U = (Puv u v).map (fun t => ((hybridCtx i t.2.1 t.2.2, proj t.1, enc t.1.1 t.1.2 i), t.2.1 i)) := by
          refine probDist_eq_of_pmf_eq fun z => ?_
          rcases z with ⟨⟨w, m0, x0⟩, o⟩
          simp only [J_U, P_i, ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          by_cases hmx : proj (m₁, m₂) = m0 ∧ enc m₁ m₂ i = x0
          · rcases hmx with ⟨hm0, hx0⟩
            -- Factor out coordinate i from the product over Fin n
            have hfact_u : ∀ (u_vec : Fin n → Ω),
                (∏ j : Fin n, (ch u).trans (enc m₁ m₂ j) (u_vec j)) =
                (ch u).trans x0 (u_vec i) * ∏ j ∈ Finset.univ.erase i, (ch u).trans (enc m₁ m₂ j) (u_vec j) := fun u_vec => by
              rw [← hx0, Finset.mul_prod_erase Finset.univ (fun j => (ch u).trans (enc m₁ m₂ j) (u_vec j)) (Finset.mem_univ i)]
            -- Sum over u_vec i (which does not affect hybridCtx i u_vec v_vec!)
            let splitU : (Fin n → Ω) ≃ Ω × ({ j : Fin n // j ≠ i } → Ω) :=
              { toFun := fun f => (f i, fun j => f j.1)
                invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
                left_inv := fun f => funext fun j => by by_cases hj : j = i <;> simp [hj]
                right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
            have hsplit_at (a : Ω) (g : {j : Fin n // j ≠ i} → Ω) :
                (splitU.symm (a, g)) i = a := dif_pos rfl
            rw [Finset.sum_mul]
            rw [Fintype.sum_equiv splitU _ (fun p => (∑ v_vec : Fin n → Ω,
                if (hybridCtx i (splitU.symm p) v_vec, proj (m₁, m₂), enc m₁ m₂ i) = (w, m0, x0)
                then (Puv u v).pmf ((m₁, m₂), splitU.symm p, v_vec) else 0) * (ch u).trans x0 o) (fun u_vec => by simp)]
            conv_rhs => rw [Fintype.sum_equiv splitU _ (fun p => ∑ v_vec : Fin n → Ω,
                if ((hybridCtx i (splitU.symm p) v_vec, proj (m₁, m₂), enc m₁ m₂ i), (splitU.symm p) i) = ((w, m0, x0), o)
                then (Puv u v).pmf ((m₁, m₂), splitU.symm p, v_vec) else 0) (fun u_vec => by simp)]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => ?_
            have hctx_indep : ∀ (a : Ω) (v_vec : Fin n → Ω),
                hybridCtx i (splitU.symm (a, g)) v_vec = hybridCtx i (splitU.symm (o, g)) v_vec := fun a v_vec => by
              funext j; unfold hybridCtx
              by_cases hlt : j.1 < i.1
              · have hne : j ≠ i := Fin.ne_of_lt hlt
                simp [hlt, splitU, hne]
              · simp [hlt]
            -- On RHS only a = o contributes; on LHS summing a over Ω gives ∑_a chU(x0, a) = 1!
            have hrhs_eq : (∑ a : Ω, ∑ v_vec : Fin n → Ω,
                if ((hybridCtx i (splitU.symm (a, g)) v_vec, proj (m₁, m₂), enc m₁ m₂ i), (splitU.symm (a, g)) i) = ((w, m0, x0), o)
                then (Puv u v).pmf ((m₁, m₂), splitU.symm (a, g), v_vec) else 0) =
                ∑ v_vec : Fin n → Ω,
                  if hybridCtx i (splitU.symm (o, g)) v_vec = w
                  then (Puv u v).pmf ((m₁, m₂), splitU.symm (o, g), v_vec) else 0 := by
              rw [Finset.sum_eq_single o]
              · refine Finset.sum_congr rfl fun v_vec _ => by simp [splitU, hm0, hx0]
              · intro a _ ha; refine Finset.sum_eq_zero fun v_vec _ => by simp [splitU, Prod.mk.injEq, ha]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            rw [hrhs_eq]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v_vec _ => ?_
            simp_rw [hctx_indep]
            by_cases hw : hybridCtx i (splitU.symm (o, g)) v_vec = w
            · simp only [hw, hm0, hx0, ↓reduceIte, hPuv_pmf, hfact_u]
              have hrest : ∀ a : Ω,
                  (∏ j ∈ Finset.univ.erase i, (ch u).trans (enc m₁ m₂ j) (splitU.symm (a, g) j)) =
                  ∏ j ∈ Finset.univ.erase i, (ch u).trans (enc m₁ m₂ j) (splitU.symm (o, g) j) := fun a =>
                Finset.prod_congr rfl fun j hj => by simp [splitU, Finset.ne_of_mem_erase hj]
              simp_rw [hrest]
              have hpull : ∀ a : Ω,
                  ((ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)).pmf (m₁, m₂) *
                    ((ch u).trans x0 (splitU.symm (a, g) i) *
                      ∏ j ∈ Finset.univ.erase i, (ch u).trans (enc m₁ m₂ j) (splitU.symm (o, g) j)) *
                    ∏ j : Fin n, (ch v).trans (enc m₁ m₂ j) (v_vec j)) * (ch u).trans x0 o =
                  ((ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)).pmf (m₁, m₂) *
                    ((ch u).trans x0 (splitU.symm (o, g) i) *
                      ∏ j ∈ Finset.univ.erase i, (ch u).trans (enc m₁ m₂ j) (splitU.symm (o, g) j)) *
                    ∏ j : Fin n, (ch v).trans (enc m₁ m₂ j) (v_vec j)) * (ch u).trans x0 a := fun a => by
                simp only [hsplit_at]; ring
              simp_rw [hpull, ← Finset.mul_sum, (ch u).sum_one x0, mul_one]
            · simp [hw]
          · simp [Prod.mk.injEq, hmx]
        have hJV_eq : J_V = (Puv u v).map (fun t => ((hybridCtx i t.2.1 t.2.2, proj t.1, enc t.1.1 t.1.2 i), t.2.2 i)) := by
          refine probDist_eq_of_pmf_eq fun z => ?_
          rcases z with ⟨⟨w, m0, x0⟩, o⟩
          simp only [J_V, P_i, ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          by_cases hmx : proj (m₁, m₂) = m0 ∧ enc m₁ m₂ i = x0
          · rcases hmx with ⟨hm0, hx0⟩
            have hfact_v : ∀ (v_vec : Fin n → Ω),
                (∏ j : Fin n, (ch v).trans (enc m₁ m₂ j) (v_vec j)) =
                (ch v).trans x0 (v_vec i) * ∏ j ∈ Finset.univ.erase i, (ch v).trans (enc m₁ m₂ j) (v_vec j) := fun v_vec => by
              rw [← hx0, Finset.mul_prod_erase Finset.univ (fun j => (ch v).trans (enc m₁ m₂ j) (v_vec j)) (Finset.mem_univ i)]
            let splitV : (Fin n → Ω) ≃ Ω × ({ j : Fin n // j ≠ i } → Ω) :=
              { toFun := fun f => (f i, fun j => f j.1)
                invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
                left_inv := fun f => funext fun j => by by_cases hj : j = i <;> simp [hj]
                right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
            have hsplit_at (a : Ω) (g : {j : Fin n // j ≠ i} → Ω) :
                (splitV.symm (a, g)) i = a := dif_pos rfl
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u_vec _ => ?_
            rw [Fintype.sum_equiv splitV _ (fun p =>
                if (hybridCtx i u_vec (splitV.symm p), proj (m₁, m₂), enc m₁ m₂ i) = (w, m0, x0)
                then (Puv u v).pmf ((m₁, m₂), u_vec, splitV.symm p) else 0) (fun v_vec => by simp)]
            conv_rhs => rw [Fintype.sum_equiv splitV _ (fun p =>
                if ((hybridCtx i u_vec (splitV.symm p), proj (m₁, m₂), enc m₁ m₂ i), (splitV.symm p) i) = ((w, m0, x0), o)
                then (Puv u v).pmf ((m₁, m₂), u_vec, splitV.symm p) else 0) (fun v_vec => by simp)]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => ?_
            have hctx_indep : ∀ a : Ω,
                hybridCtx i u_vec (splitV.symm (a, g)) = hybridCtx i u_vec (splitV.symm (o, g)) := fun a => by
              funext j; unfold hybridCtx
              by_cases hlt : j.1 < i.1
              · simp [hlt]
              · by_cases hgt : i.1 < j.1
                · have hne : j ≠ i := (Fin.ne_of_lt hgt).symm
                  simp [hlt, hgt, splitV, hne]
                · simp [hlt, hgt]
            have hrhs_eq : (∑ a : Ω,
                if ((hybridCtx i u_vec (splitV.symm (a, g)), proj (m₁, m₂), enc m₁ m₂ i), (splitV.symm (a, g)) i) = ((w, m0, x0), o)
                then (Puv u v).pmf ((m₁, m₂), u_vec, splitV.symm (a, g)) else 0) =
                if hybridCtx i u_vec (splitV.symm (o, g)) = w
                then (Puv u v).pmf ((m₁, m₂), u_vec, splitV.symm (o, g)) else 0 := by
              rw [Finset.sum_eq_single o]
              · simp [splitV, hm0, hx0]
              · intro a _ ha; simp [splitV, Prod.mk.injEq, ha]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            rw [hrhs_eq]
            simp_rw [hctx_indep]
            by_cases hw : hybridCtx i u_vec (splitV.symm (o, g)) = w
            · simp only [hw, hm0, hx0, ↓reduceIte, Finset.sum_mul, hPuv_pmf, hfact_v]
              have hrest : ∀ a : Ω,
                  (∏ j ∈ Finset.univ.erase i, (ch v).trans (enc m₁ m₂ j) (splitV.symm (a, g) j)) =
                  ∏ j ∈ Finset.univ.erase i, (ch v).trans (enc m₁ m₂ j) (splitV.symm (o, g) j) := fun a =>
                Finset.prod_congr rfl fun j hj => by simp [splitV, Finset.ne_of_mem_erase hj]
              simp_rw [hrest]
              have hpull : ∀ a : Ω,
                  ((ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)).pmf (m₁, m₂) *
                    (∏ j : Fin n, (ch u).trans (enc m₁ m₂ j) (u_vec j)) *
                    ((ch v).trans x0 (splitV.symm (a, g) i) *
                      ∏ j ∈ Finset.univ.erase i, (ch v).trans (enc m₁ m₂ j) (splitV.symm (o, g) j))) * (ch v).trans x0 o =
                  ((ProbDist.uniform : ProbDist (Fin M₁ × Fin M₂)).pmf (m₁, m₂) *
                    (∏ j : Fin n, (ch u).trans (enc m₁ m₂ j) (u_vec j)) *
                    ((ch v).trans x0 (splitV.symm (o, g) i) *
                      ∏ j ∈ Finset.univ.erase i, (ch v).trans (enc m₁ m₂ j) (splitV.symm (o, g) j))) * (ch v).trans x0 a := fun a => by
                simp only [hsplit_at]; ring
              simp_rw [hpull, ← Finset.mul_sum, (ch v).sum_one x0, mul_one]
            · simp [hw]
          · simp [Prod.mk.injEq, hmx]
        -- Chain rule: I((Fin m, W); U) = I(W; U) + I(Fin m; U | W)
        have hch_MW : ∀ (Q3 : ProbDist (Fin m × (Fin n → Option (Ω ⊕ Ω)) × Ω)),
            mutualInfo (Q3.map (fun t => ((t.1, t.2.1), t.2.2))) =
            mutualInfo (Q3.map (fun t => (t.2.1, t.2.2))) +
            condMutualInfo (Q3.map (fun t => (t.1, t.2.2, t.2.1))) := by
          intro Q3
          unfold mutualInfo condMutualInfo
          simp only [Bridge.map_comp_eq, Function.comp_def]
          have hf1 : (Q3.map (fun t => ((t.1, t.2.1), t.2.2))).fst = Q3.map (fun t => (t.1, t.2.1)) := by
            refine probDist_eq_of_pmf_eq fun mw => ?_
            simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases h : (t.1, t.2.1) = mw
            · rw [if_pos h, Finset.sum_eq_single t.2.2]; · simp [h]
              · intro o _ ho; rw [ite_eq_right]; intro heq; exact ho (Prod.mk.inj heq).2.symm
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · rw [if_neg h]; refine Finset.sum_eq_zero fun o _ => by simp only [Prod.mk.injEq, h, false_and, ↓reduceIte]
          have hs1 : (Q3.map (fun t => ((t.1, t.2.1), t.2.2))).snd = Q3.map (fun t => t.2.2) := by
            refine probDist_eq_of_pmf_eq fun o => ?_
            simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases h : t.2.2 = o
            · rw [if_pos h, Finset.sum_eq_single (t.1, t.2.1)]; · simp [h]
              · intro mw _ hmw; rw [ite_eq_right]; intro heq; exact hmw (Prod.mk.inj heq).1.symm
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · rw [if_neg h]; refine Finset.sum_eq_zero fun mw _ => by simp only [Prod.mk.injEq, h, and_false, ↓reduceIte]
          have hf2 : (Q3.map (fun t => (t.2.1, t.2.2))).fst = Q3.map (fun t => t.2.1) := by
            refine probDist_eq_of_pmf_eq fun w => ?_
            simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases h : t.2.1 = w
            · rw [if_pos h, Finset.sum_eq_single t.2.2]; · simp [h]
              · intro o _ ho; rw [ite_eq_right]; intro heq; exact ho (Prod.mk.inj heq).2.symm
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · rw [if_neg h]; refine Finset.sum_eq_zero fun o _ => by simp only [Prod.mk.injEq, h, false_and, ↓reduceIte]
          have hs2 : (Q3.map (fun t => (t.2.1, t.2.2))).snd = Q3.map (fun t => t.2.2) := by
            refine probDist_eq_of_pmf_eq fun o => ?_
            simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases h : t.2.2 = o
            · rw [if_pos h, Finset.sum_eq_single t.2.1]; · simp [h]
              · intro w _ hw; rw [ite_eq_right]; intro heq; exact hw (Prod.mk.inj heq).1.symm
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · rw [if_neg h]; refine Finset.sum_eq_zero fun w _ => by simp only [Prod.mk.injEq, h, and_false, ↓reduceIte]
          let e1 : ((Fin m × (Fin n → Option (Ω ⊕ Ω))) × Ω) ≃ (Fin m × Ω × (Fin n → Option (Ω ⊕ Ω))) :=
            { toFun := fun t => (t.1.1, t.2, t.1.2), invFun := fun t => ((t.1, t.2.2), t.2.1),
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
          have he1 : Q3.map (fun t => (t.1, t.2.2, t.2.1)) = (Q3.map (fun t => ((t.1, t.2.1), t.2.2))).map e1 := by
            rw [Bridge.map_comp_eq]; rfl
          have he2 : Q3.map (fun t => (t.2.2, t.2.1)) =
              (Q3.map (fun t => (t.2.1, t.2.2))).map (Equiv.prodComm _ _) := by
            rw [Bridge.map_comp_eq]; rfl
          rw [hf1, hs1, hf2, hs2, he1, he2,
            Bridge.shannonEntropy_map_equiv e1, Bridge.shannonEntropy_map_equiv (Equiv.prodComm _ _)]
          ring
        have hMW_U := hch_MW (P_Muv.map (fun t => (t.1, hybridCtx i t.2.1 t.2.2, t.2.1 i)))
        have hMW_V := hch_MW (P_Muv.map (fun t => (t.1, hybridCtx i t.2.1 t.2.2, t.2.2 i)))
        have hce := edge_concaveEnv_le (ch u) (ch v) P_i (f := fp.f r u v) (s := fp.s r u v)
          (t := fp.t r u v) (g := fp.g r u v)
        dsimp only at hce
        rw [hPi_X] at hce
        have hce' :
            (fp.g r u v + fp.s r u v) * mutualInfo (J_U.map (fun z => (z.1.1, z.2))) +
            (fp.t r u v - fp.g r u v) * mutualInfo (J_V.map (fun z => (z.1.1, z.2))) +
            (fp.f r u v + fp.s r u v) * condMutualInfo (J_U.map (fun z => (z.1.2.1, z.2, z.1.1))) +
            (fp.t r u v - fp.f r u v) * condMutualInfo (J_V.map (fun z => (z.1.2.1, z.2, z.1.1))) ≤
            edgeObj r u v (pX i) := hce
        rw [hJU_eq, hJV_eq] at hce'
        simp only [P_Muv, Bridge.map_comp_eq, Function.comp_def] at hce' hMW_U hMW_V ⊢
        rw [hMW_U, hMW_V]
        linarith only [hce']
      -- Combine hcs, hhyb, hfwd, hbwd with ∑ i, hcoord i
      have hsum_c : ∑ i : Fin n,
          (fp.f r u v * (condMutualInfo (P_Muv.map (fun t => (t.1, t.2.1 i, hybridCtx i t.2.1 t.2.2))) -
                         condMutualInfo (P_Muv.map (fun t => (t.1, t.2.2 i, hybridCtx i t.2.1 t.2.2)))) +
           fp.g r u v * (mutualInfo (P_Muv.map (fun t => (hybridCtx i t.2.1 t.2.2, t.2.1 i))) -
                         mutualInfo (P_Muv.map (fun t => (hybridCtx i t.2.1 t.2.2, t.2.2 i)))) +
           fp.s r u v * mutualInfo (P_Muv.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.1 i))) +
           fp.t r u v * mutualInfo (P_Muv.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.2 i)))) ≤
          ∑ i : Fin n, edgeObj r u v (pX i) :=
        Finset.sum_le_sum fun i _ => hcoord i
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_c
      rw [hcs, hhyb] at hsum_c
      have hs_le := mul_le_mul_of_nonneg_left hfwd (fp.s_nonneg r u v)
      have ht_le := mul_le_mul_of_nonneg_left hbwd (fp.t_nonneg r u v)
      linarith only [hsum_c, hs_le, ht_le]
    fin_cases r
    · have h := hproj (fun t => t.1)
      have h1 : ((Puv u v).map (fun t => (t.1.1, t.2.1, t.2.2))).map (fun t => (t.1, t.2.1)) =
          (Q u).map (fun p => (p.1.1, p.2)) := by
        rw [← hPuv_fst u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      have h2 : ((Puv u v).map (fun t => (t.1.1, t.2.1, t.2.2))).map (fun t => (t.1, t.2.2)) =
          (Q v).map (fun p => (p.1.1, p.2)) := by
        rw [← hPuv_snd u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      have h3 : ((Puv u v).map (fun t => (t.1.1, t.2.1, t.2.2))).map (fun t => t.2.1) = (Q u).map Prod.snd := by
        rw [← hPuv_fst u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      have h4 : ((Puv u v).map (fun t => (t.1.1, t.2.1, t.2.2))).map (fun t => t.2.2) = (Q v).map Prod.snd := by
        rw [← hPuv_snd u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      dsimp only [IM, Sigma] at h ⊢
      rw [h1, h2, h3, h4] at h
      exact h
    · have h := hproj (fun t => t.2)
      have h1 : ((Puv u v).map (fun t => (t.1.2, t.2.1, t.2.2))).map (fun t => (t.1, t.2.1)) =
          (Q u).map (fun p => (p.1.2, p.2)) := by
        rw [← hPuv_fst u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      have h2 : ((Puv u v).map (fun t => (t.1.2, t.2.1, t.2.2))).map (fun t => (t.1, t.2.2)) =
          (Q v).map (fun p => (p.1.2, p.2)) := by
        rw [← hPuv_snd u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      have h3 : ((Puv u v).map (fun t => (t.1.2, t.2.1, t.2.2))).map (fun t => t.2.1) = (Q u).map Prod.snd := by
        rw [← hPuv_fst u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      have h4 : ((Puv u v).map (fun t => (t.1.2, t.2.1, t.2.2))).map (fun t => t.2.2) = (Q v).map Prod.snd := by
        rw [← hPuv_snd u v]
        simp only [Bridge.map_comp_eq, Function.comp_def]
      dsimp only [IM, Sigma] at h ⊢
      rw [h1, h2, h3, h4] at h
      exact h
  -- Apply flow_algebraic_master with edgeCsiszar = f*(IM u - IM v) - g*(Sigma v - Sigma u),
  -- edgeFwd = s*(IM u + Sigma u), edgeBwd = t*(IM v + Sigma v)!
  have hmaster := flow_algebraic_master fp IM
    (fun r u => by
      dsimp only [IM]
      split <;> exact Bridge.mutualInfo_nonneg _)
    Sigma (fun u => seqTotalCorr_nonneg _)
    sinkSum (fun u => by
      dsimp only [IM, sinkSum, Sigma]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      exact joint_sink_le hM₁ hM₂ (ch u) enc)
    (fun r u v => fp.f r u v * (IM r u - IM r v) - fp.g r u v * (Sigma v - Sigma u))
    (fun r u v => by ring)
    (fun r u v => fp.s r u v * (IM r u + Sigma u))
    (fun r u v => by linarith)
    (fun r u v => fp.t r u v * (IM r v + Sigma v))
    (fun r u v => by linarith)
  have hbound_edges :
      (∑ r : Fin 2, ∑ u : V, ∑ v : V,
        ((fp.f r u v * (IM r u - IM r v) - fp.g r u v * (Sigma v - Sigma u)) +
         fp.s r u v * (IM r u + Sigma u) + fp.t r u v * (IM r v + Sigma v))) ≤
      ∑ i : Fin n, ∑ r : Fin 2, ∑ u : V, ∑ v : V, edgeObj r u v (pX i) := by
    calc
      _ ≤ ∑ r : Fin 2, ∑ u : V, ∑ v : V, ∑ i : Fin n, edgeObj r u v (pX i) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ =>
          Finset.sum_le_sum fun v _ => hedge_all r u v
      _ = ∑ r : Fin 2, ∑ u : V, ∑ i : Fin n, ∑ v : V, edgeObj r u v (pX i) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ r : Fin 2, ∑ i : Fin n, ∑ u : V, ∑ v : V, edgeObj r u v (pX i) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hbound_sinks :
      (∑ u : V, fp.mu u * sinkSum u) = ∑ i : Fin n, ∑ u : V, fp.mu u * (ch u).mutualInfo (pX i) := by
    simp_rw [sinkSum, Finset.mul_sum]; rw [Finset.sum_comm]
  have hRHS : (∑ i : Fin n, ∑ u : V, fp.mu u * (ch u).mutualInfo (pX i)) +
      (∑ i : Fin n, ∑ r : Fin 2, ∑ u : V, ∑ v : V, edgeObj r u v (pX i)) =
      ∑ i : Fin n, flowObjective fp ch (pX i) := by
    rw [← Finset.sum_add_distrib]; rfl
  have h := hmaster.trans (add_le_add le_rfl hbound_edges)
  rw [hbound_sinks, hRHS] at h
  exact h

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flow_nletter_operational_bound
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
