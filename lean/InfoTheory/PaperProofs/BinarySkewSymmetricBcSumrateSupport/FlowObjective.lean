import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowIdentities

/-! # The finite single-letter flow objective and its two-auxiliary specialization -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- Idempotence of `concaveEnv`: `C[C[f]](p) = C[f](p)` for bounded-above `f`. -/
theorem concaveEnv_idem {ι : Type*} [Fintype ι] {f : ProbDist ι → ℝ}
    (hf : BddAbove (Set.range f)) (p : ProbDist ι) :
    concaveEnv (concaveEnv f) p = concaveEnv f p := by
  apply le_antisymm
  · refine concaveEnv_le_of_concave (fun r w q p' hw0 hw1 hmean => ?_) (fun _ => le_rfl) p
    -- Jensen for concaveEnv f over a finite convex combination (induction on r)
    induction r generalizing p' with
    | zero => simp at hw1
    | succ r ih =>
      by_cases h0 : w 0 = 1
      · have hrest : ∀ j : Fin r, w j.succ = 0 := fun j => by
          have hle : w 0 + w j.succ ≤ ∑ k : Fin (r + 1), w k := by
            rw [Fin.sum_univ_succ]
            linarith [Finset.single_le_sum (fun k _ => hw0 k.succ) (Finset.mem_univ j)]
          linarith [hw0 j.succ]
        have hp' : p' = q 0 := probDist_eq_of_pmf_eq fun x => by
          have := hmean x
          rw [Fin.sum_univ_succ] at this
          simp [h0, hrest] at this
          exact this.symm
        rw [Fin.sum_univ_succ, hp']; simp [h0, hrest]
      · have hw0_lt : w 0 < 1 := lt_of_le_of_ne
          (by have := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ 0); linarith) h0
        have hrem_pos : 0 < 1 - w 0 := by linarith
        let w' : Fin r → ℝ := fun j => w j.succ / (1 - w 0)
        have hw'0 : ∀ j, 0 ≤ w' j := fun j => div_nonneg (hw0 j.succ) hrem_pos.le
        have hw'1 : ∑ j : Fin r, w' j = 1 := by
          simp only [w', ← Finset.sum_div]
          rw [div_eq_one_iff_eq hrem_pos.ne']
          rw [Fin.sum_univ_succ] at hw1; linarith
        let q' : ProbDist ι :=
          { pmf := fun x => ∑ j : Fin r, w' j * (q j.succ).pmf x
            nonneg := fun x => Finset.sum_nonneg fun j _ => mul_nonneg (hw'0 j) ((q j.succ).nonneg x)
            sum_one := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, (q _).sum_one, mul_one, hw'1] }
        have hih := ih w' (fun j => q j.succ) q' hw'0 hw'1 (fun _ => rfl)
        have hmix : p' = ProbDist.mix (w 0) (hw0 0) hw0_lt.le (q 0) q' :=
          probDist_eq_of_pmf_eq fun x => by
            have := hmean x
            rw [Fin.sum_univ_succ] at this
            simp only [ProbDist.mix, q', w', Finset.mul_sum]
            rw [← this]; congr 1
            refine Finset.sum_congr rfl fun j _ => by field_simp [hrem_pos.ne']
        have hc := concaveEnv_concave hf (hw0 0) hw0_lt.le (q 0) q'
        rw [← hmix] at hc
        rw [Fin.sum_univ_succ]
        have hmul : ∑ j : Fin r, w j.succ * concaveEnv f (q j.succ) =
            (1 - w 0) * ∑ j : Fin r, w' j * concaveEnv f (q j.succ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp only [w']; field_simp [hrem_pos.ne']
        rw [hmul]
        nlinarith [mul_le_mul_of_nonneg_left hih hrem_pos.le]
  · exact le_concaveEnv (concaveEnv_bddAbove hf) p

/-- Single-letter flow converse objective `Φ_flow(p_X)` on the RHS of eq. `eq:flow_bound`. -/
noncomputable def flowObjective {X Ω V : Type*} [Fintype X] [Fintype Ω] [Fintype V] [DecidableEq V]
    {uY uZ : V} (fp : FlowParams V uY uZ) (ch : V → DMC X Ω) (pX : ProbDist X) : ℝ :=
  (∑ u : V, fp.mu u * (ch u).mutualInfo pX) +
  ∑ r : Fin 2, ∑ u : V, ∑ v : V,
    ((fp.g r u v + fp.s r u v) * (ch u).mutualInfo pX +
     (fp.t r u v - fp.g r u v) * (ch v).mutualInfo pX +
     concaveEnv (fun q => (fp.f r u v - fp.g r u v) * ((ch u).mutualInfo q - (ch v).mutualInfo q) +
       concaveEnv (fun r' => (fp.f r u v - fp.t r u v) * (ch v).mutualInfo r' -
         (fp.f r u v + fp.s r u v) * (ch u).mutualInfo r') q) pX)

/-- The two-receiver auxiliary objective on an arbitrary finite input alphabet. -/
noncomputable def finiteFGKLam {X : Type*} [Fintype X]
    (IY IZ IG IK : ProbDist X → ℝ) (lam : ℝ) (p : ProbDist X) : ℝ :=
  ((1 + lam) / 2) * (IY p + IZ p) +
  concaveEnv (fun q => ((1 - lam) / 2) * (IY q - IG q) + concaveEnv (fun r => IG r - IY r) q) p +
  concaveEnv (fun q => ((1 - lam) / 2) * (IZ q - IK q) + concaveEnv (fun r => IK r - IZ r) q) p +
  concaveEnv (fun q => ((1 - lam) / 2) * IK q - ((1 + lam) / 2) * IG q) p +
  concaveEnv (fun q => ((1 - lam) / 2) * IG q - ((1 + lam) / 2) * IK q) p

/-- Algebraic specialization of the flow objective in Theorem 2 for any finite input. -/
theorem twoAuxFlowObjective_eq_finiteFGKLam {X Ω : Type*} [Fintype X] [Fintype Ω]
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (chY chZ chG chK : DMC X Ω)
    (hbddKG : BddAbove (Set.range (fun r : ProbDist X =>
      ((1 - lam) / 2) * chK.mutualInfo r - ((1 + lam) / 2) * chG.mutualInfo r)))
    (hbddGK : BddAbove (Set.range (fun r : ProbDist X =>
      ((1 - lam) / 2) * chG.mutualInfo r - ((1 + lam) / 2) * chK.mutualInfo r)))
    (p : ProbDist X) :
    let ch : TwoAuxNode → DMC X Ω := fun u => match u with
      | .Y => chY | .Z => chZ | .G => chG | .K => chK
    flowObjective (twoAuxFlowParams lam h0 h1) ch p =
      finiteFGKLam chY.mutualInfo chZ.mutualInfo chG.mutualInfo chK.mutualInfo lam p := by
  intro ch
  have hsum : ∀ (h : TwoAuxNode → ℝ), ∑ u : TwoAuxNode, h u = h .Y + h .Z + h .G + h .K := fun h => by
    have : (Finset.univ : Finset TwoAuxNode) = {.Y, .Z, .G, .K} := by decide
    rw [this]; simp [add_assoc]
  have hc0 : concaveEnv (fun _ : ProbDist (X) => (0 : ℝ)) p = 0 :=
    le_antisymm (concaveEnv_le_const (fun _ => le_rfl) p)
      (le_concaveEnv ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ p)
  have hc0_fun : (fun q : ProbDist (X) => concaveEnv (fun _ : ProbDist (X) => (0 : ℝ)) q) =
      fun _ => 0 := funext fun q =>
    le_antisymm (concaveEnv_le_const (fun _ => le_rfl) q)
      (le_concaveEnv ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ q)
  unfold flowObjective finiteFGKLam
  simp only [Fin.sum_univ_two, hsum, twoAuxFlowParams, ch]
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    zero_add, add_zero, sub_zero, zero_sub, zero_mul, one_mul, sub_self, hc0_fun, hc0]
  have h1' : (fun q => (1 - (1 + lam) / 2) * (chY.mutualInfo q - chG.mutualInfo q) +
      concaveEnv (fun r => chG.mutualInfo r - chY.mutualInfo r) q) =
      fun q => ((1 - lam) / 2) * (chY.mutualInfo q - chG.mutualInfo q) +
        concaveEnv (fun r => chG.mutualInfo r - chY.mutualInfo r) q := by
    funext q; ring
  have h2' : (fun q => (1 - (1 + lam) / 2) * (chZ.mutualInfo q - chK.mutualInfo q) +
      concaveEnv (fun r => chK.mutualInfo r - chZ.mutualInfo r) q) =
      fun q => ((1 - lam) / 2) * (chZ.mutualInfo q - chK.mutualInfo q) +
        concaveEnv (fun r => chK.mutualInfo r - chZ.mutualInfo r) q := by
    funext q; ring
  have h3' : (fun r => ((1 - lam) / 2) * chK.mutualInfo r - ((1 - lam) / 2 + lam) * chG.mutualInfo r) =
      fun r => ((1 - lam) / 2) * chK.mutualInfo r - ((1 + lam) / 2) * chG.mutualInfo r := by
    funext r; ring
  have h4' : (fun r => ((1 - lam) / 2) * chG.mutualInfo r - ((1 - lam) / 2 + lam) * chK.mutualInfo r) =
      fun r => ((1 - lam) / 2) * chG.mutualInfo r - ((1 + lam) / 2) * chK.mutualInfo r := by
    funext r; ring
  rw [h1', h2', h3', h4', concaveEnv_idem hbddKG, concaveEnv_idem hbddGK]
  ring

/-- **Theorem 2, algebraic specialization of `flowObjective (twoAuxFlowParams lam)` to `funcFGKlam`:** -/
theorem twoAuxFlowObjective_eq_funcFGKlam {Ω : Type*} [Fintype Ω]
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (chY chZ chG chK : DMC (BoolVec 1) Ω)
    (νG νK : BlackwellMeasure 1)
    (hG : ∀ p, chG.mutualInfo p = blackwellMI νG p)
    (hK : ∀ p, chK.mutualInfo p = blackwellMI νK p)
    (p : ProbDist (BoolVec 1)) :
    let ch : TwoAuxNode → DMC (BoolVec 1) Ω := fun u => match u with
      | .Y => chY | .Z => chZ | .G => chG | .K => chK
    flowObjective (twoAuxFlowParams lam h0 h1) ch p =
      funcFGKlam chY.mutualInfo chZ.mutualInfo lam νG νK p := by
  intro ch
  have hbdd (c d : DMC (BoolVec 1) Ω) (ν : BlackwellMeasure 1)
      (h : ∀ p, c.mutualInfo p = blackwellMI ν p) :
      BddAbove (Set.range (fun r : ProbDist (BoolVec 1) =>
        ((1 - lam) / 2) * c.mutualInfo r - ((1 + lam) / 2) * d.mutualInfo r)) := by
    refine ⟨((1 - lam) / 2) * (2 : ℝ) ^ 1, ?_⟩
    rintro _ ⟨r, rfl⟩
    change ((1 - lam) / 2) * c.mutualInfo r - ((1 + lam) / 2) * d.mutualInfo r ≤ _
    rw [h r]
    have hc := blackwellMI_le ν r
    have hd := Bridge.mutualInfo_nonneg (d.joint r)
    change 0 ≤ d.mutualInfo r at hd
    exact (sub_le_self _ (mul_nonneg (by linarith) hd)).trans
      (mul_le_mul_of_nonneg_left hc (by linarith))
  calc
    flowObjective (twoAuxFlowParams lam h0 h1) ch p =
        finiteFGKLam chY.mutualInfo chZ.mutualInfo chG.mutualInfo chK.mutualInfo lam p :=
      twoAuxFlowObjective_eq_finiteFGKLam h0 h1 chY chZ chG chK
        (hbdd chK chG νK hK) (hbdd chG chK νG hG) p
    _ = funcFGKlam chY.mutualInfo chZ.mutualInfo lam νG νK p := by
      simp only [finiteFGKLam, funcFGKlam, hG, hK]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.twoAuxFlowObjective_eq_finiteFGKLam,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.twoAuxFlowObjective_eq_funcFGKlam] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
