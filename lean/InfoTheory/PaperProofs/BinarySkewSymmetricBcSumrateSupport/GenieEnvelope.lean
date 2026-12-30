import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.SlopeObstruction
import InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers

/-!
# Degraded-genie envelope for the BSSC

Analytical verification of Proposition 3. The channel- and envelope-specific inequalities use
the cited Gohari–Nair Theorem 8 as an explicit hypothesis.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannelThreeReceivers (map_pair_fst map_pair_snd)

/-! ### Proposition 3 (`prop:gn_thm8`): Analytical Averaging & Concavity Identity -/

/-- **Proposition 3 (`prop:gn_thm8`), algebraic averaging step:**
For any `λ ∈ [0, 1]`, the two inequalities `R ≤ m₀ + A₁ + min B₁ B₂` and
`R ≤ m₀ + B₂ + min A₁ A₂` imply
`R ≤ m₀ + ((1 + λ)/2) A₁ + ((1 - λ)/2) A₂ + ((1 + λ)/2) B₂ + ((1 - λ)/2) B₁`. -/
theorem gn_thm8_lambda_avg {R m0 A1 A2 B1 B2 lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (h31f : R ≤ m0 + A1 + min B1 B2) (h31g : R ≤ m0 + B2 + min A1 A2) :
    R ≤ m0 + ((1 + lam) / 2) * A1 + ((1 - lam) / 2) * A2 +
      ((1 + lam) / 2) * B2 + ((1 - lam) / 2) * B1 := by
  have hb1 : min B1 B2 ≤ B1 := min_le_left _ _
  have hb2 : min B1 B2 ≤ B2 := min_le_right _ _
  have ha1 : min A1 A2 ≤ A1 := min_le_left _ _
  have ha2 : min A1 A2 ≤ A2 := min_le_right _ _
  have h1' : R ≤ m0 + A1 + lam * B2 + (1 - lam) * B1 := by nlinarith
  have h2' : R ≤ m0 + B2 + lam * A1 + (1 - lam) * A2 := by nlinarith
  linarith

/-- **Proposition 3 (`prop:gn_thm8`), concavity identity:**
For any joint distribution `P` of `(X, Y, J, Ĵ)`,
`I(X, Ĵ; J) + I(X; Y | J) = I(X; Y, J) + I(Ĵ; J | X)`. -/
theorem gn_thm8_concavity_identity {X Y J Jhat : Type*}
    [Fintype X] [Fintype Y] [Fintype J] [Fintype Jhat]
    (P : ProbDist (X × Y × J × Jhat)) :
    mutualInfo (P.map (fun t => ((t.1, t.2.2.2), t.2.2.1))) +
    condMutualInfo (P.map (fun t => (t.1, t.2.1, t.2.2.1))) =
    mutualInfo (P.map (fun t => (t.1, (t.2.1, t.2.2.1)))) +
    condMutualInfo (P.map (fun t => (t.2.2.2, t.2.2.1, t.1))) := by
  unfold mutualInfo condMutualInfo
  simp only [Bridge.map_comp_eq]
  -- Reduce every marginal to a canonical projection of P and match entropies via bijections
  have hfst1 : (P.map (fun t => ((t.1, t.2.2.2), t.2.2.1))).fst = P.map (fun t => (t.1, t.2.2.2)) := by
    classical
    refine probDist_eq_of_pmf_eq fun xj => ?_
    simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.1, t.2.2.2) = xj
    · rw [if_pos h, Finset.sum_eq_single t.2.2.1]
      · simp [h]
      · intro j _ hj; simp [hj.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun j _ => by simp [h]
  have hsnd1 : (P.map (fun t => ((t.1, t.2.2.2), t.2.2.1))).snd = P.map (fun t => t.2.2.1) := by
    classical
    refine probDist_eq_of_pmf_eq fun j => ?_
    simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.2.2.1 = j
    · rw [if_pos h, Finset.sum_eq_single (t.1, t.2.2.2)]
      · simp [h]
      · intro xj _ hxj; simp [hxj.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun xj _ => by simp [h]
  have hfst2 : (P.map (fun t => (t.1, (t.2.1, t.2.2.1)))).fst = P.map (fun t => t.1) := by
    classical
    refine probDist_eq_of_pmf_eq fun x => ?_
    simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.1 = x
    · rw [if_pos h, Finset.sum_eq_single (t.2.1, t.2.2.1)]
      · simp [h]
      · intro yj _ hyj; simp [hyj.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun yj _ => by simp [h]
  have hsnd2 : (P.map (fun t => (t.1, (t.2.1, t.2.2.1)))).snd = P.map (fun t => (t.2.1, t.2.2.1)) := by
    classical
    refine probDist_eq_of_pmf_eq fun yj => ?_
    simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.2.1, t.2.2.1) = yj
    · rw [if_pos h, Finset.sum_eq_single t.1]
      · simp [h]
      · intro x _ hx; simp [hx.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun x _ => by simp [h]
  -- Bijections for reordered tuples
  let e1 : ((X × Jhat) × J) ≃ (Jhat × J × X) :=
    { toFun := fun p => (p.1.2, p.2, p.1.1)
      invFun := fun p => ((p.2.2, p.1), p.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let e2 : (X × Jhat) ≃ (Jhat × X) := Equiv.prodComm X Jhat
  let e3 : (X × J) ≃ (J × X) := Equiv.prodComm X J
  have he1 : P.map (fun t => (t.2.2.2, t.2.2.1, t.1)) =
      (P.map (fun t => ((t.1, t.2.2.2), t.2.2.1))).map e1 := by rw [Bridge.map_comp_eq]; rfl
  have he2 : P.map (fun t => (t.2.2.2, t.1)) = (P.map (fun t => (t.1, t.2.2.2))).map e2 := by
    rw [Bridge.map_comp_eq]; rfl
  have he3 : P.map (fun t => (t.2.2.1, t.1)) = (P.map (fun t => (t.1, t.2.2.1))).map e3 := by
    rw [Bridge.map_comp_eq]; rfl
  rw [hfst1, hsnd1, hfst2, hsnd2]
  change (shannonEntropy (P.map (fun t => (t.1, t.2.2.2))) + shannonEntropy (P.map (fun t => t.2.2.1)) -
          shannonEntropy (P.map (fun t => ((t.1, t.2.2.2), t.2.2.1)))) +
         (shannonEntropy (P.map (fun t => (t.1, t.2.2.1))) + shannonEntropy (P.map (fun t => (t.2.1, t.2.2.1))) -
          shannonEntropy (P.map (fun t => (t.1, t.2.1, t.2.2.1))) - shannonEntropy (P.map (fun t => t.2.2.1))) =
         (shannonEntropy (P.map (fun t => t.1)) + shannonEntropy (P.map (fun t => (t.2.1, t.2.2.1))) -
          shannonEntropy (P.map (fun t => (t.1, t.2.1, t.2.2.1)))) +
         (shannonEntropy (P.map (fun t => (t.2.2.2, t.1))) + shannonEntropy (P.map (fun t => (t.2.2.1, t.1))) -
          shannonEntropy (P.map (fun t => (t.2.2.2, t.2.2.1, t.1))) - shannonEntropy (P.map (fun t => t.1)))
  rw [he1, he2, he3, Bridge.shannonEntropy_map_equiv e1, Bridge.shannonEntropy_map_equiv e2,
    Bridge.shannonEntropy_map_equiv e3]
  ring

/-! ### Derivation of `eq:gn_thm8_env` from `GohariNair22Thm8` -/

/-- Exact conditional Markov decomposition for `A - X - (B, C)`:
for `P : ProbDist (A × X)` and a channel `W : DMC X (B × C)`, letting `Q` be the joint
distribution of `(A, X, B, C)`,
`I(A; B | C) = I(X; B | C) - ∑_a P(a) I(X; B | C, A = a)`. -/
lemma condMutualInfo_markov_decomp {A X B C : Type*}
    [Fintype A] [Fintype X] [Fintype B] [Fintype C]
    (W : DMC X (B × C)) (P : ProbDist (A × X)) :
    let Q : ProbDist ((A × X) × (B × C)) :=
      { pmf := fun z => P.pmf z.1 * W.trans z.1.2 z.2
        nonneg := fun z => mul_nonneg (P.nonneg _) (W.nonneg _ _)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one] }
    let Qx := W.joint P.snd
    condMutualInfo (Q.map (fun z => (z.1.1, z.2.1, z.2.2))) +
      (∑ a : A, if ha : P.fst.pmf a = 0 then 0 else
        let pa : ProbDist X :=
          { pmf := fun x => P.pmf (a, x) / P.fst.pmf a
            nonneg := fun x => div_nonneg (P.nonneg (a, x)) (P.fst.nonneg a)
            sum_one := by rw [← Finset.sum_div]; exact div_self ha }
        P.fst.pmf a * condMutualInfo ((W.joint pa).map (fun z => (z.1, z.2.1, z.2.2)))) =
      condMutualInfo (Qx.map (fun z => (z.1, z.2.1, z.2.2))) := by
  classical
  intro Q Qx
  -- Express condMutualInfo via conditional entropies and use dmc_mutualInfo_markov_decomp on (B, C) and C!
  -- Specifically: I(X; B | C) = I(X; B, C) - I(X; C) and I(A; B | C) = I(A; B, C) - I(A; C)!
  let WC : DMC X C := Known.Operational.marginalSnd W
  have hXC (q : ProbDist X) : (W.joint q).map (fun z => (z.1, z.2.2)) = WC.joint q := by
    refine probDist_eq_of_pmf_eq fun ⟨x, c⟩ => ?_
    simp only [ProbDist.map, DMC.joint, WC, marginalSnd, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc
        simp [hc]
      · simp
    · intro x' _ hx
      simp [hx]
    · simp
  have hBC (q : ProbDist X) :
      condMutualInfo ((W.joint q).map (fun z => (z.1, z.2.1, z.2.2))) =
        W.mutualInfo q - WC.mutualInfo q := by
    have hW : (W.joint q).map (fun z => (z.1, z.2.1, z.2.2)) = W.joint q :=
      Known.Certificates.BroadcastChannel.map_id_eq _
    have hC : (W.joint q).map (fun z => z.2.2) = (WC.joint q).snd := by
      rw [← map_snd_eq_snd, ← hXC, Bridge.map_comp_eq]
      rfl
    unfold DMC.mutualInfo mutualInfo condMutualInfo
    rw [hW, hXC, hC, dmc_joint_fst, dmc_joint_fst,
      show (W.joint q).map (fun z => (z.2.1, z.2.2)) = (W.joint q).snd from map_snd_eq_snd _]
    ring
  have hA_sub : condMutualInfo (Q.map (fun z => (z.1.1, z.2.1, z.2.2))) =
      mutualInfo (Q.map (fun z => (z.1.1, z.2))) - mutualInfo (Q.map (fun z => (z.1.1, z.2.2))) := by
    unfold mutualInfo condMutualInfo
    simp only [Bridge.map_comp_eq, Function.comp_def, map_pair_fst, map_pair_snd, Prod.eta]
    ring
  have hdec1 := dmc_mutualInfo_markov_decomp W P
  have hdec2 := dmc_mutualInfo_markov_decomp WC P
  have hQ1 : Q.map (fun z => (z.1.1, z.2)) =
      { pmf := fun ay => ∑ x : X, P.pmf (ay.1, x) * W.trans x ay.2
        nonneg := fun ay => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (W.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y x => P.pmf (_, x) * W.trans x y)]
          simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
          rw [← Fintype.sum_prod_type, P.sum_one] } := by
    refine probDist_eq_of_pmf_eq fun ⟨a, b, c⟩ => ?_
    simp only [ProbDist.map, Q, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [Prod.mk.injEq, hc']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro b' _ hb'; refine Finset.sum_eq_zero fun c' _ => by simp [Prod.mk.injEq, hb']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro a' _ ha'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b' _ =>
        Finset.sum_eq_zero fun c' _ => by simp [Prod.mk.injEq, ha']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hQ2 : Q.map (fun z => (z.1.1, z.2.2)) =
      { pmf := fun ac => ∑ x : X, P.pmf (ac.1, x) * WC.trans x ac.2
        nonneg := fun ac => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (WC.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c x => P.pmf (_, x) * WC.trans x c)]
          simp_rw [← Finset.mul_sum, WC.sum_one, mul_one]
          rw [← Fintype.sum_prod_type, P.sum_one] } := by
    refine probDist_eq_of_pmf_eq fun ⟨a, c⟩ => ?_
    simp only [ProbDist.map, Q, WC, Known.Operational.marginalSnd, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Prod.mk.injEq, hc']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro a' _ ha'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c' _ => by simp [Prod.mk.injEq, ha']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hA_sub, hQ1, hQ2, hBC P.snd]
  simp_rw [hBC]
  have hsub : (∑ a : A, if ha : P.fst.pmf a = 0 then 0 else
      P.fst.pmf a * (W.mutualInfo { pmf := fun x => P.pmf (a, x) / P.fst.pmf a, nonneg := fun x => div_nonneg (P.nonneg (a, x)) (P.fst.nonneg a), sum_one := by rw [← Finset.sum_div]; exact div_self ha } -
        WC.mutualInfo { pmf := fun x => P.pmf (a, x) / P.fst.pmf a, nonneg := fun x => div_nonneg (P.nonneg (a, x)) (P.fst.nonneg a), sum_one := by rw [← Finset.sum_div]; exact div_self ha })) =
      (∑ a : A, if ha : P.fst.pmf a = 0 then 0 else
        P.fst.pmf a * W.mutualInfo { pmf := fun x => P.pmf (a, x) / P.fst.pmf a, nonneg := fun x => div_nonneg (P.nonneg (a, x)) (P.fst.nonneg a), sum_one := by rw [← Finset.sum_div]; exact div_self ha }) -
      (∑ a : A, if ha : P.fst.pmf a = 0 then 0 else
        P.fst.pmf a * WC.mutualInfo { pmf := fun x => P.pmf (a, x) / P.fst.pmf a, nonneg := fun x => div_nonneg (P.nonneg (a, x)) (P.fst.nonneg a), sum_one := by rw [← Finset.sum_div]; exact div_self ha }) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by by_cases ha : P.fst.pmf a = 0 <;> simp [ha]; ring
  rw [hsub]; linarith

/-- Helper: chain rule `I((A, C); B) = I(C; B) + I(A; B | C)`. -/
private lemma mutualInfo_pair_eq_add_condMutualInfo {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] (Q : ProbDist (A × B × C)) :
    mutualInfo (Q.map (fun t => ((t.1, t.2.2), t.2.1))) =
    mutualInfo (Q.map (fun t => (t.2.2, t.2.1))) + condMutualInfo (Q.map (fun t => (t.1, t.2.1, t.2.2))) := by
  classical
  unfold mutualInfo condMutualInfo
  simp only [Bridge.map_comp_eq, Function.comp_def]
  have hf1 : (Q.map (fun t => ((t.1, t.2.2), t.2.1))).fst = Q.map (fun t => (t.1, t.2.2)) := by
    refine probDist_eq_of_pmf_eq fun ac => ?_
    simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.1, t.2.2) = ac
    · rw [if_pos h, Finset.sum_eq_single t.2.1]; · simp [h]
      · intro b _ hb; rw [ite_eq_right]; intro heq; exact hb (Prod.mk.inj heq).2.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun b _ => by simp only [Prod.mk.injEq, h, false_and, ↓reduceIte]
  have hs1 : (Q.map (fun t => ((t.1, t.2.2), t.2.1))).snd = Q.map (fun t => t.2.1) := by
    refine probDist_eq_of_pmf_eq fun b => ?_
    simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.2.1 = b
    · rw [if_pos h, Finset.sum_eq_single (t.1, t.2.2)]; · simp [h]
      · intro ac _ hac; rw [ite_eq_right]; intro heq; exact hac (Prod.mk.inj heq).1.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun ac _ => by simp only [Prod.mk.injEq, h, and_false, ↓reduceIte]
  have hf2 : (Q.map (fun t => (t.2.2, t.2.1))).fst = Q.map (fun t => t.2.2) := by
    refine probDist_eq_of_pmf_eq fun c => ?_
    simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.2.2 = c
    · rw [if_pos h, Finset.sum_eq_single t.2.1]; · simp [h]
      · intro b _ hb; rw [ite_eq_right]; intro heq; exact hb (Prod.mk.inj heq).2.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun b _ => by simp only [Prod.mk.injEq, h, false_and, ↓reduceIte]
  have hs2 : (Q.map (fun t => (t.2.2, t.2.1))).snd = Q.map (fun t => t.2.1) := by
    refine probDist_eq_of_pmf_eq fun b => ?_
    simp only [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.2.1 = b
    · rw [if_pos h, Finset.sum_eq_single t.2.2]; · simp [h]
      · intro c _ hc; rw [ite_eq_right]; intro heq; exact hc (Prod.mk.inj heq).1.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]; refine Finset.sum_eq_zero fun c _ => by simp only [Prod.mk.injEq, h, and_false, ↓reduceIte]
  let e1 : ((A × C) × B) ≃ (A × B × C) :=
    { toFun := fun t => (t.1.1, t.2, t.1.2), invFun := fun t => ((t.1, t.2.2), t.2.1),
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
  have he1 : Q.map (fun t => (t.1, t.2.1, t.2.2)) =
      (Q.map (fun t => ((t.1, t.2.2), t.2.1))).map e1 := by rw [Bridge.map_comp_eq]; rfl
  have he2 : Q.map (fun t => (t.2.1, t.2.2)) =
      (Q.map (fun t => (t.2.2, t.2.1))).map (Equiv.prodComm C B) := by rw [Bridge.map_comp_eq]; rfl
  rw [hf1, hs1, hf2, hs2, he1, he2,
    Bridge.shannonEntropy_map_equiv e1, Bridge.shannonEntropy_map_equiv (Equiv.prodComm C B)]
  ring

/-- Helper: chain rule `I(A₂; B | A₁, C) = I((A₁, A₂); B | C) - I(A₁; B | C)`. -/
private lemma condMutualInfo_chain_pair {A₁ A₂ B C : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype B] [Fintype C] (Q : ProbDist (A₁ × A₂ × B × C)) :
    condMutualInfo (Q.map (fun t => (t.2.1, t.2.2.1, (t.1, t.2.2.2)))) =
    condMutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2))) -
    condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) := by
  unfold condMutualInfo
  simp only [Bridge.map_comp_eq, Function.comp_def]
  let e1 : (A₂ × (A₁ × C)) ≃ ((A₁ × A₂) × C) :=
    { toFun := fun t => ((t.2.1, t.1), t.2.2), invFun := fun t => (t.1.2, (t.1.1, t.2)),
      left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e2 : (B × (A₁ × C)) ≃ (A₁ × B × C) :=
    { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, (t.1, t.2.2)),
      left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
  let e3 : (A₂ × B × (A₁ × C)) ≃ ((A₁ × A₂) × B × C) :=
    { toFun := fun t => ((t.2.2.1, t.1), t.2.1, t.2.2.2), invFun := fun t => (t.1.2, t.2.1, (t.1.1, t.2.2)),
      left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
  have he1 : Q.map (fun t => ((t.1, t.2.1), t.2.2.2)) = (Q.map (fun t => (t.2.1, (t.1, t.2.2.2)))).map e1 := by
    rw [Bridge.map_comp_eq]; rfl
  have he2 : Q.map (fun t => (t.1, t.2.2.1, t.2.2.2)) = (Q.map (fun t => (t.2.2.1, (t.1, t.2.2.2)))).map e2 := by
    rw [Bridge.map_comp_eq]; rfl
  have he3 : Q.map (fun t => ((t.1, t.2.1), t.2.2.1, t.2.2.2)) = (Q.map (fun t => (t.2.1, t.2.2.1, (t.1, t.2.2.2)))).map e3 := by
    rw [Bridge.map_comp_eq]; rfl
  rw [he1, he2, he3, Bridge.shannonEntropy_map_equiv e1, Bridge.shannonEntropy_map_equiv e2,
    Bridge.shannonEntropy_map_equiv e3]
  ring

/-- Helper: under Markov chain `A - X - (B, C)`, `I(X; B | A, C) = I(X; B | C) - I(A; B | C)`. -/
private lemma condMutualInfo_markov_sub {A X B C : Type*}
    [Fintype A] [Fintype X] [Fintype B] [Fintype C]
    (W : DMC X (B × C)) (P : ProbDist (A × X)) :
    let J : ProbDist ((A × X) × (B × C)) :=
      { pmf := fun z => P.pmf z.1 * W.trans z.1.2 z.2
        nonneg := fun z => mul_nonneg (P.nonneg _) (W.nonneg _ _)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one] }
    condMutualInfo (J.map (fun z => (z.1.2, z.2.1, (z.1.1, z.2.2)))) =
      condMutualInfo ((W.joint P.snd).map (fun z => (z.1, z.2.1, z.2.2))) -
      condMutualInfo (J.map (fun z => (z.1.1, z.2.1, z.2.2))) := by
  classical
  intro J
  have hch1 := condMutualInfo_chain_pair (J.map (fun z => (z.1.1, z.1.2, z.2.1, z.2.2)))
  have hch2 := condMutualInfo_chain_pair (J.map (fun z => (z.1.2, z.1.1, z.2.1, z.2.2)))
  simp only [Bridge.map_comp_eq, Function.comp_def] at hch1 hch2
  -- I(A; B | X, C) = 0 by Markov chain A - X - (B, C)
  have hmk : condMutualInfo (J.map (fun z => (z.1.1, z.2.1, (z.1.2, z.2.2)))) = 0 := by
    rw [Bridge.condMutualInfo_eq_zero_iff]
    set Q := J.map (fun z => (z.1.1, z.2.1, (z.1.2, z.2.2)))
    have hQ : ∀ a b x c, Q.pmf (a, b, (x, c)) = P.pmf (a, x) * W.trans x (b, c) := fun a b x c => by
      simp only [Q, ProbDist.map, J, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single c]; · simp
            · intro c' _ hc'; simp only [Prod.mk.injEq, hc', and_false, ↓reduceIte]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro b' _ hb'; refine Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, hb', false_and, and_false, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro x' _ hx'; refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, hx', false_and, and_false, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro a' _ ha'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun b' _ =>
          Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, ha', false_and, ↓reduceIte]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    refine probDist_eq_of_pmf_eq fun t => ?_
    rcases t with ⟨a, b, ⟨x, c⟩⟩
    have hQ1 : (Q.map (fun t => (t.1, t.2.2))).pmf (a, (x, c)) = P.pmf (a, x) * ∑ b' : B, W.trans x (b', c) := by
      simp only [ProbDist.map, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single c]; · simp [hQ]
          · intro c' _ hc'; simp only [Prod.mk.injEq, hc', and_false, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro x' _ hx'; refine Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, hx', false_and, and_false, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun x' _ =>
          Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, ha', false_and, ↓reduceIte]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hQ2 : (Q.map (fun t => (t.2.1, t.2.2))).pmf (b, (x, c)) = (∑ a' : A, P.pmf (a', x)) * W.trans x (b, c) := by
      simp only [ProbDist.map, Fintype.sum_prod_type]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single c]; · simp [hQ]
          · intro c' _ hc'; simp only [Prod.mk.injEq, hc', and_false, ↓reduceIte]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro x' _ hx'; refine Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, hx', false_and, and_false, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro b' _ hb'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, hb', false_and, ↓reduceIte]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hQ3 : (Q.map (fun t => t.2.2)).pmf (x, c) = (∑ a' : A, P.pmf (a', x)) * ∑ b' : B, W.trans x (b', c) := by
      simp only [ProbDist.map, Fintype.sum_prod_type]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single c]; · simp [hQ]
        · intro c' _ hc'; simp only [Prod.mk.injEq, hc', and_false, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro x' _ hx'; refine Finset.sum_eq_zero fun c' _ => by simp only [Prod.mk.injEq, hx', false_and, ↓reduceIte]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp only [Bridge.condIndepDist]
    by_cases hxc0 : (Q.map (fun t => t.2.2)).pmf (x, c) = 0
    · rw [if_pos hxc0, hQ]; rw [hQ3] at hxc0
      rcases mul_eq_zero.mp hxc0 with hP0 | hW0
      · have hle := Finset.single_le_sum (fun a' _ => P.nonneg (a', x)) (Finset.mem_univ a)
        rw [show P.pmf (a, x) = 0 from le_antisymm (by linarith) (P.nonneg _), zero_mul]
      · have hle := Finset.single_le_sum (fun b' _ => W.nonneg x (b', c)) (Finset.mem_univ b)
        rw [show W.trans x (b, c) = 0 from le_antisymm (by linarith) (W.nonneg _ _), mul_zero]
    · rw [if_neg hxc0, hQ1, hQ2, hQ3, hQ]; rw [hQ3] at hxc0
      field_simp [left_ne_zero_of_mul hxc0, right_ne_zero_of_mul hxc0]
  have hsw : condMutualInfo (J.map (fun z => ((z.1.2, z.1.1), z.2.1, z.2.2))) =
      condMutualInfo (J.map (fun z => ((z.1.1, z.1.2), z.2.1, z.2.2))) := by
    have : J.map (fun z => ((z.1.1, z.1.2), z.2.1, z.2.2)) =
        (J.map (fun z => ((z.1.2, z.1.1), z.2.1, z.2.2))).map
          (fun t => (Equiv.prodComm X A t.1, Equiv.refl B t.2.1, Equiv.refl C t.2.2)) := by
      rw [Bridge.map_comp_eq]; rfl
    rw [this, condMutualInfo_map_equiv]
  have hXeq : J.map (fun z => (z.1.2, z.2.1, z.2.2)) =
      (W.joint P.snd).map (fun z => (z.1, z.2.1, z.2.2)) := by
    rw [show (fun z : X × (B × C) => (z.1, z.2.1, z.2.2)) = id by rfl,
      Known.Certificates.BroadcastChannel.map_id_eq]
    refine probDist_eq_of_pmf_eq fun ⟨x, b, c⟩ => ?_
    simp only [ProbDist.map, J, DMC.joint, ProbDist.snd, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc
          simp [hc]
        · simp
      · intro b' _ hb
        simp [hb]
      · simp
    · intro x' _ hx
      simp [hx]
    · simp
  rw [hXeq] at hch2
  linarith

private noncomputable def genieProject {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (f : Y → Z) : DMC X Z where
  trans x z := ((dmcRow W x).map f).pmf z
  nonneg x z := ((dmcRow W x).map f).nonneg z
  sum_one x := ((dmcRow W x).map f).sum_one

private def genieAuxJoint {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    (W : DMC X Y) (P : ProbDist A) (input : A → X) : ProbDist (A × Y) where
  pmf ay := P.pmf ay.1 * W.trans (input ay.1) ay.2
  nonneg ay := mul_nonneg (P.nonneg _) (W.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one]

private lemma genieAuxJoint_project {A X Y Z : Type*}
    [Fintype A] [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (P : ProbDist A) (input : A → X) (f : Y → Z) :
    (genieAuxJoint W P input).map (fun ay => (ay.1, f ay.2)) =
      genieAuxJoint (genieProject W f) P input := by
  classical
  refine probDist_eq_of_pmf_eq fun ⟨a, z⟩ => ?_
  simp only [ProbDist.map, genieProject, genieAuxJoint, dmcRow, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single a, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : f y = z <;> simp [hy]
  · intro a' _ ha
    simp [ha]
  · simp

private lemma genieProject_joint {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (f : Y → Z) (p : ProbDist X) :
    (genieProject W f).joint p = (W.joint p).map (fun xy => (xy.1, f xy.2)) :=
  (genieAuxJoint_project W p id f).symm

private lemma genieCondMutualInfo_le_one {B C : Type*} [Fintype B] [Fintype C]
    (P : ProbDist (Bool × B × C)) : condMutualInfo P ≤ 1 := by
  have h₁ := Bridge.condEntropy_le_log2_card (P.map (fun z => (z.1, z.2.2)))
  have h₂ := Bridge.condEntropy_nonneg P
  have hl : log2 (Fintype.card Bool) = 1 := by
    simp [Fintype.card_bool, log2, div_self (Real.log_pos one_lt_two).ne']
  rw [hl] at h₁
  unfold condMutualInfo condEntropy at *
  rw [map_pair_snd] at h₁
  rw [map_snd_eq_snd] at *
  linarith

private lemma genieAuxJoint_reindex {A B X Y : Type*}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (W : DMC X Y) (P : ProbDist A) (input : A → X) (label : A → B) :
    (genieAuxJoint W P input).map (fun ay => ((label ay.1, input ay.1), ay.2)) =
      genieAuxJoint W (P.map (fun a => (label a, input a))) Prod.snd := by
  classical
  refine probDist_eq_of_pmf_eq fun ⟨⟨b, x⟩, y⟩ => ?_
  simp only [genieAuxJoint, ProbDist.map, Fintype.sum_prod_type, Finset.sum_mul, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : label a = b
  · by_cases hx : input a = x
    · simp only [hl, hx, true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp [hx]
  · simp [hl]

private lemma genieAuxJoint_project_reindex {A B X Y Z : Type*}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMC X Y) (P : ProbDist A) (input : A → X) (label : A → B) (f : Y → Z) :
    (genieAuxJoint W P input).map (fun ay => ((label ay.1, input ay.1), f ay.2)) =
      genieAuxJoint (genieProject W f) (P.map (fun a => (label a, input a))) Prod.snd := by
  have h := genieAuxJoint_reindex (genieProject W f) P input label
  rw [← genieAuxJoint_project W P input f, Bridge.map_comp_eq] at h
  exact h

private lemma genieAuxJoint_conditioning_swap {X A B C D : Type*}
    [Fintype X] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Q : ProbDist (X × B × ((A × C) × D))) :
    condMutualInfo (Q.map (fun z => (z.1, z.2.1, z.2.2.1.2, z.2.2.1.1, z.2.2.2))) =
      condMutualInfo Q := by
  let e : ((A × C) × D) ≃ (C × A × D) :=
    { toFun := fun z => (z.1.2, z.1.1, z.2)
      invFun := fun z => ((z.2.1, z.1), z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact condMutualInfo_map_equiv Q (Equiv.refl X) (Equiv.refl B) e

private lemma genieAuxJoint_project_label {A B X Y Z T : Type*}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
    (W : DMC X Y) (P : ProbDist A) (input : A → X) (label : A → B) (f : Y → Z) (g : Z → T) :
    (genieAuxJoint W P input).map (fun ay => (label ay.1, g (f ay.2))) =
      (genieAuxJoint (genieProject W f) (P.map (fun a => (label a, input a))) Prod.snd).map
        (fun bz => (bz.1.1, g bz.2)) := by
  rw [← genieAuxJoint_project_reindex W P input label f, Bridge.map_comp_eq]
  rfl

private lemma genie_pmf_forget_label {A W K X : Type*}
    [Fintype A] [Fintype W] [Fintype K] [Fintype X]
    (P : ProbDist A) (f : A → W) (g : A → K) (h : A → X) (w : W) (x : X) :
    (P.map (fun a => (f a, h a))).pmf (w, x) =
      ∑ k : K, (P.map (fun a => ((f a, g a), h a))).pmf ((w, k), x) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hw : f a = w <;> by_cases hx : h a = x <;> simp [hw, hx, Prod.mk.injEq]

private lemma genieFiber_le {W K : Type*} [Fintype W] [Fintype K]
    (PWX : ProbDist (W × Bool)) (PKX : ProbDist ((W × K) × Bool))
    (hPK : ∀ w x, PWX.pmf (w, x) = ∑ k : K, PKX.pmf ((w, k), x))
    (f : ProbDist Bool → ℝ) (hf_bdd : BddAbove (Set.range f)) :
      (∑ wk : W × K, if hwk : PKX.fst.pmf wk = 0 then 0 else
        PKX.fst.pmf wk * f {
          pmf := fun x => PKX.pmf (wk, x) / PKX.fst.pmf wk
          nonneg := fun x => div_nonneg (PKX.nonneg _) (PKX.fst.nonneg _)
          sum_one := by rw [← Finset.sum_div]; exact div_self hwk }) ≤
      ∑ w : W, if hw : PWX.fst.pmf w = 0 then 0 else
        PWX.fst.pmf w * concaveEnv f
          { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w,
            nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _),
            sum_one := by rw [← Finset.sum_div]; exact div_self hw } := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun w _ => ?_
  have hPW_fst : PWX.fst.pmf w = ∑ k : K, PKX.fst.pmf (w, k) := by
    simp only [ProbDist.fst, hPK]; exact Finset.sum_comm
  by_cases hw : PWX.fst.pmf w = 0
  · rw [dif_pos hw]
    refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
    have hwk0 : PKX.fst.pmf (w, k) = 0 :=
      le_antisymm (by have := Finset.single_le_sum (fun k' _ => PKX.fst.nonneg (w, k')) (Finset.mem_univ k); linarith) (PKX.fst.nonneg _)
    rw [dif_pos hwk0]
  · rw [dif_neg hw]
    let qw : ProbDist Bool :=
      { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w
        nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _)
        sum_one := by rw [← Finset.sum_div]; exact div_self hw }
    have e := Fintype.equivFin K
    let wt : Fin (Fintype.card K) → ℝ := fun j => PKX.fst.pmf (w, e.symm j) / PWX.fst.pmf w
    let qt : Fin (Fintype.card K) → ProbDist Bool := fun j =>
      if hwk : PKX.fst.pmf (w, e.symm j) = 0 then qw else
        { pmf := fun x => PKX.pmf ((w, e.symm j), x) / PKX.fst.pmf (w, e.symm j)
          nonneg := fun x => div_nonneg (PKX.nonneg _) (PKX.fst.nonneg _)
          sum_one := by rw [← Finset.sum_div]; exact div_self hwk }
    have hcomb := convexComb_le_concaveEnv hf_bdd qw wt qt
      (fun j => div_nonneg (PKX.fst.nonneg _) (PWX.fst.nonneg w))
      (by simp only [wt]; rw [Fintype.sum_equiv e.symm _ (fun k => PKX.fst.pmf (w, k) / PWX.fst.pmf w) (fun _ => rfl),
            ← Finset.sum_div, ← hPW_fst, div_self hw])
      (fun x => by
        simp only [wt, qt, qw]
        rw [Fintype.sum_equiv e.symm _
          (fun k => (PKX.fst.pmf (w, k) / PWX.fst.pmf w) *
            (if hwk : PKX.fst.pmf (w, k) = 0 then qw else
              { pmf := fun x => PKX.pmf ((w, k), x) / PKX.fst.pmf (w, k)
                nonneg := fun x => div_nonneg (PKX.nonneg _) (PKX.fst.nonneg _)
                sum_one := by rw [← Finset.sum_div]; exact div_self hwk }).pmf x) (fun _ => rfl)]
        rw [hPK w x, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hwk : PKX.fst.pmf (w, k) = 0
        · rw [dif_pos hwk, hwk, zero_div, zero_mul]
          have h0 : PKX.pmf ((w, k), x) = 0 :=
            le_antisymm (by have := Finset.single_le_sum (fun x' _ => PKX.nonneg ((w, k), x')) (Finset.mem_univ x); have : PKX.fst.pmf (w, k) = ∑ x', PKX.pmf ((w, k), x') := rfl; linarith) (PKX.nonneg _)
          rw [h0, zero_div]
        · rw [dif_neg hwk]; dsimp only; field_simp [hw, hwk])
    have hmul := mul_le_mul_of_nonneg_left hcomb (PWX.fst.nonneg w)
    refine le_trans (le_of_eq ?_) hmul
    rw [Finset.mul_sum]
    have hsum :
        (∑ j, PWX.fst.pmf w * (wt j * f (qt j))) =
          ∑ k : K, PWX.fst.pmf w * (PKX.fst.pmf (w, k) / PWX.fst.pmf w *
            f (if hk : PKX.fst.pmf (w, k) = 0 then qw else
              { pmf := fun x => PKX.pmf ((w, k), x) / PKX.fst.pmf (w, k)
                nonneg := fun x => div_nonneg (PKX.nonneg _) (PKX.fst.nonneg _)
                sum_one := by rw [← Finset.sum_div]; exact div_self hk })) := by
      refine Fintype.sum_equiv e.symm _ _ ?_
      intro j
      rfl
    change _ = ∑ j, PWX.fst.pmf w * (wt j * f (qt j))
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hwk : PKX.fst.pmf (w, k) = 0
    · simp [hwk]
    · rw [dif_neg hwk, dif_neg hwk]; field_simp [hw]

set_option maxHeartbeats 1200000 in
/-- Helper: general fiber concave-envelope bound for one half of Proposition 3 (`prop:gn_thm8`).
Applies uniformly to both the `W_a`-side (`(Y, Ĵ, J)`) and the `W_b`-side (`(Z, J, Ĵ)`). -/
private lemma gn_thm8_fiber_bound {W U V B₁ B₂ C : Type*}
    [Fintype W] [Fintype U] [Fintype V] [Fintype B₁] [Fintype B₂] [Fintype C]
    (ch : DMC Bool (B₁ × B₂ × C)) (P : ProbDist (W × U × V × Bool))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let J0 : ProbDist ((W × U × V × Bool) × (B₁ × B₂ × C)) :=
      { pmf := fun z => P.pmf z.1 * ch.trans z.1.2.2.2 z.2
        nonneg := fun z => mul_nonneg (P.nonneg z.1) (ch.nonneg z.1.2.2.2 z.2)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ch.sum_one, mul_one, P.sum_one] }
    let I₁ := fun q : ProbDist Bool => condMutualInfo ((ch.joint q).map (fun z => (z.1, z.2.1, z.2.2.2)))
    let I₂ := fun q : ProbDist Bool => condMutualInfo ((ch.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2)))
    let I_XC := fun q : ProbDist Bool => mutualInfo ((ch.joint q).map (fun z => ((z.1, z.2.2.2), z.2.2.1)))
    let px := P.map (fun t => t.2.2.2)
    (1 / 2 : ℝ) * (condMutualInfo (J0.map (fun z => (z.1.1, z.2.1, z.2.2.2))) +
        mutualInfo (J0.map (fun z => ((z.1.1, z.2.2.2), z.2.2.1)))) +
      ((1 + lam) / 2) * (condMutualInfo (J0.map (fun z => (z.1.2.1, z.2.1, (z.1.1, z.2.2.2)))) +
        condMutualInfo (J0.map (fun z => (z.1.2.2.2, z.2.2.1, (z.1.2.1, z.1.1, z.2.2.2))))) +
      ((1 - lam) / 2) * (condMutualInfo (J0.map (fun z => (z.1.2.2.1, z.2.2.1, (z.1.1, z.2.2.2)))) +
        condMutualInfo (J0.map (fun z => (z.1.2.2.2, z.2.1, (z.1.2.2.1, z.1.1, z.2.2.2))))) ≤
      (1 / 2 : ℝ) * (I₁ px + I_XC px) +
      concaveEnv (fun q => (lam / 2) * (I₁ q - I₂ q) +
        ((1 + lam) / 2) * concaveEnv (fun r => I₂ r - I₁ r) q +
        ((1 - lam) / 2) * concaveEnv (fun r => I₁ r - I₂ r) q) px := by
  classical
  intro J0 I₁ I₂ I_XC px
  -- Two marginal channels ch1 : Bool → B₁ × C and ch2 : Bool → B₂ × C
  let ch1 := genieProject ch (fun z => (z.1, z.2.2))
  let ch2 := genieProject ch (fun z => (z.2.1, z.2.2))
  have hI₁_eq (q : ProbDist Bool) :
      I₁ q = condMutualInfo ((ch1.joint q).map (fun z => (z.1, z.2.1, z.2.2))) := by
    rw [genieProject_joint, Bridge.map_comp_eq]
    rfl
  have hI₂_eq (q : ProbDist Bool) :
      I₂ q = condMutualInfo ((ch2.joint q).map (fun z => (z.1, z.2.1, z.2.2))) := by
    rw [genieProject_joint, Bridge.map_comp_eq]
    rfl
  have hbdd_21 : BddAbove (Set.range (fun r : ProbDist Bool => I₂ r - I₁ r)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, rfl⟩
    change I₂ q - I₁ q ≤ 1
    exact (sub_le_self _ (Bridge.condMutualInfo_nonneg _)).trans (genieCondMutualInfo_le_one _)
  have hbdd_12 : BddAbove (Set.range (fun r : ProbDist Bool => I₁ r - I₂ r)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, rfl⟩
    change I₁ q - I₂ q ≤ 1
    exact (sub_le_self _ (Bridge.condMutualInfo_nonneg _)).trans (genieCondMutualInfo_le_one _)
  have hbdd_out : BddAbove (Set.range (fun q : ProbDist Bool =>
      (lam / 2) * (I₁ q - I₂ q) + ((1 + lam) / 2) * concaveEnv (fun r => I₂ r - I₁ r) q +
      ((1 - lam) / 2) * concaveEnv (fun r => I₁ r - I₂ r) q)) := by
    obtain ⟨M1, hM1⟩ := concaveEnv_bddAbove hbdd_21
    obtain ⟨M2, hM2⟩ := concaveEnv_bddAbove hbdd_12
    obtain ⟨M3, hM3⟩ := hbdd_12
    exact ⟨(lam / 2) * M3 + ((1 + lam) / 2) * M1 + ((1 - lam) / 2) * M2, by
      rintro _ ⟨q, rfl⟩; have := hM1 ⟨q, rfl⟩; have := hM2 ⟨q, rfl⟩; have := hM3 ⟨q, rfl⟩; nlinarith⟩
  -- Define PWX, PWUX, PWVX
  let PWX : ProbDist (W × Bool) := P.map (fun t => (t.1, t.2.2.2))
  let PWUX : ProbDist ((W × U) × Bool) := P.map (fun t => ((t.1, t.2.1), t.2.2.2))
  let PWVX : ProbDist ((W × V) × Bool) := P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))
  have hPWX_snd : PWX.snd = px := map_pair_snd _ _ _
  have hPWUX_snd : PWUX.snd = px := map_pair_snd _ _ _
  have hPWVX_snd : PWVX.snd = px := map_pair_snd _ _ _
  -- Apply condMutualInfo_markov_decomp to PWX, PWUX, PWVX on ch1 and ch2!
  have hdW1 := condMutualInfo_markov_decomp ch1 PWX
  have hdW2 := condMutualInfo_markov_decomp ch2 PWX
  have hdWU1 := condMutualInfo_markov_decomp ch1 PWUX
  have hdWU2 := condMutualInfo_markov_decomp ch2 PWUX
  have hdWV1 := condMutualInfo_markov_decomp ch1 PWVX
  have hdWV2 := condMutualInfo_markov_decomp ch2 PWVX
  dsimp only at hdW1 hdW2 hdWU1 hdWU2 hdWV1 hdWV2
  rw [hPWX_snd, ← hI₁_eq] at hdW1; simp_rw [← hI₁_eq] at hdW1
  rw [hPWX_snd, ← hI₂_eq] at hdW2; simp_rw [← hI₂_eq] at hdW2
  rw [hPWUX_snd, ← hI₁_eq] at hdWU1; simp_rw [← hI₁_eq] at hdWU1
  rw [hPWUX_snd, ← hI₂_eq] at hdWU2; simp_rw [← hI₂_eq] at hdWU2
  rw [hPWVX_snd, ← hI₁_eq] at hdWV1; simp_rw [← hI₁_eq] at hdWV1
  rw [hPWVX_snd, ← hI₂_eq] at hdWV2; simp_rw [← hI₂_eq] at hdWV2
  have hmW1 := genieAuxJoint_project_label ch P (fun t => t.2.2.2)
    (fun t => t.1) (fun z => (z.1, z.2.2)) id
  change _ = (genieAuxJoint ch1 PWX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2)) at hmW1
  change condMutualInfo ((genieAuxJoint ch1 PWX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2))) + _ = _ at hdW1
  rw [← hmW1] at hdW1
  have hmW2 := genieAuxJoint_project_label ch P (fun t => t.2.2.2)
    (fun t => t.1) (fun z => (z.2.1, z.2.2)) id
  change _ = (genieAuxJoint ch2 PWX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2)) at hmW2
  change condMutualInfo ((genieAuxJoint ch2 PWX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2))) + _ = _ at hdW2
  rw [← hmW2] at hdW2
  have hmWU1 := genieAuxJoint_project_label ch P (fun t => t.2.2.2)
    (fun t => (t.1, t.2.1)) (fun z => (z.1, z.2.2)) id
  change _ = (genieAuxJoint ch1 PWUX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2)) at hmWU1
  change condMutualInfo ((genieAuxJoint ch1 PWUX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2))) + _ = _ at hdWU1
  rw [← hmWU1] at hdWU1
  have hmWU2 := genieAuxJoint_project_label ch P (fun t => t.2.2.2)
    (fun t => (t.1, t.2.1)) (fun z => (z.2.1, z.2.2)) id
  change _ = (genieAuxJoint ch2 PWUX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2)) at hmWU2
  change condMutualInfo ((genieAuxJoint ch2 PWUX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2))) + _ = _ at hdWU2
  rw [← hmWU2] at hdWU2
  have hmWV1 := genieAuxJoint_project_label ch P (fun t => t.2.2.2)
    (fun t => (t.1, t.2.2.1)) (fun z => (z.1, z.2.2)) id
  change _ = (genieAuxJoint ch1 PWVX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2)) at hmWV1
  change condMutualInfo ((genieAuxJoint ch1 PWVX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2))) + _ = _ at hdWV1
  rw [← hmWV1] at hdWV1
  have hmWV2 := genieAuxJoint_project_label ch P (fun t => t.2.2.2)
    (fun t => (t.1, t.2.2.1)) (fun z => (z.2.1, z.2.2)) id
  change _ = (genieAuxJoint ch2 PWVX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2)) at hmWV2
  change condMutualInfo ((genieAuxJoint ch2 PWVX Prod.snd).map
    (fun z => (z.1.1, z.2.1, z.2.2))) + _ = _ at hdWV2
  rw [← hmWV2] at hdWV2
  -- Rewrite the 6 LHS terms via chain rules and condMutualInfo_markov_sub
  have hWC : mutualInfo (J0.map (fun z => ((z.1.1, z.2.2.2), z.2.2.1))) =
      I_XC px - I₂ px + condMutualInfo (J0.map (fun z => (z.1.1, z.2.2.1, z.2.2.2))) := by
    have hA := mutualInfo_pair_eq_add_condMutualInfo (J0.map (fun z => (z.1.1, z.2.2.1, z.2.2.2)))
    have hX := mutualInfo_pair_eq_add_condMutualInfo ((ch.joint px).map (fun z => (z.1, z.2.2.1, z.2.2.2)))
    simp only [Bridge.map_comp_eq, Function.comp_def] at hA hX
    have hCB : J0.map (fun z => (z.2.2.2, z.2.2.1)) = (ch.joint px).map (fun z => (z.2.2.2, z.2.2.1)) := by
      let input : (W × U × V × Bool) → Bool := fun t => t.2.2.2
      let proj : B₁ × B₂ × C → C × B₂ := fun z => (z.2.2, z.2.1)
      have h := genieAuxJoint_project ch P input proj
      have h₀ := congrArg (ProbDist.map Prod.snd) h
      rw [Bridge.map_comp_eq, map_snd_eq_snd] at h₀
      change J0.map (fun z => (z.2.2.2, z.2.2.1)) =
        (genieAuxJoint (genieProject ch proj) P input).snd at h₀
      rw [h₀, show (ch.joint px).map (fun z => (z.2.2.2, z.2.2.1)) =
          ((ch.joint px).map (fun z => (z.1, proj z.2))).map Prod.snd by
        rw [Bridge.map_comp_eq]; rfl, ← genieProject_joint ch proj px, map_snd_eq_snd]
      refine probDist_eq_of_pmf_eq fun t => ?_
      unfold ProbDist.snd DMC.joint genieAuxJoint px
      exact Bridge.sum_pmf_mul_comp P input (fun x => (genieProject ch proj).trans x t)
    rw [hA, hCB]; dsimp only [I_XC, I₂]; linarith
  have hU1 : condMutualInfo (J0.map (fun z => (z.1.2.1, z.2.1, (z.1.1, z.2.2.2)))) =
      condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.1), z.2.1, z.2.2.2))) -
      condMutualInfo (J0.map (fun z => (z.1.1, z.2.1, z.2.2.2))) := by
    have h := condMutualInfo_chain_pair (J0.map (fun z => (z.1.1, z.1.2.1, z.2.1, z.2.2.2)))
    simpa [Bridge.map_comp_eq, Function.comp_def] using h
  have hV2 : condMutualInfo (J0.map (fun z => (z.1.2.2.1, z.2.2.1, (z.1.1, z.2.2.2)))) =
      condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.2.1), z.2.2.1, z.2.2.2))) -
      condMutualInfo (J0.map (fun z => (z.1.1, z.2.2.1, z.2.2.2))) := by
    have h := condMutualInfo_chain_pair (J0.map (fun z => (z.1.1, z.1.2.2.1, z.2.2.1, z.2.2.2)))
    simpa [Bridge.map_comp_eq, Function.comp_def] using h
  have hX2 : condMutualInfo (J0.map (fun z => (z.1.2.2.2, z.2.2.1, (z.1.2.1, z.1.1, z.2.2.2)))) =
      I₂ px - condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.1), z.2.2.1, z.2.2.2))) := by
    have hs := condMutualInfo_markov_sub ch2 PWUX
    dsimp only at hs
    change condMutualInfo ((genieAuxJoint ch2 PWUX Prod.snd).map
      (fun z => (z.1.2, z.2.1, (z.1.1, z.2.2)))) =
      _ - condMutualInfo ((genieAuxJoint ch2 PWUX Prod.snd).map
        (fun z => (z.1.1, z.2.1, z.2.2))) at hs
    rw [hPWUX_snd, ← hI₂_eq, ← hmWU2] at hs
    have hm := congrArg (ProbDist.map (fun z : ((W × U) × Bool) × (B₂ × C) =>
      (z.1.2, z.2.1, (z.1.1, z.2.2)))) (genieAuxJoint_project_reindex ch P
        (fun t => t.2.2.2) (fun t => (t.1, t.2.1)) (fun z => (z.2.1, z.2.2)))
    rw [Bridge.map_comp_eq] at hm
    change (J0.map (fun z => (z.1.2.2.2, z.2.2.1, ((z.1.1, z.1.2.1), z.2.2.2)))) =
      (genieAuxJoint ch2 PWUX Prod.snd).map (fun z => (z.1.2, z.2.1, (z.1.1, z.2.2))) at hm
    rw [← hm] at hs
    simp only [id] at hs
    have hswap := genieAuxJoint_conditioning_swap
        (J0.map (fun z => (z.1.2.2.2, z.2.2.1, ((z.1.1, z.1.2.1), z.2.2.2))))
    rw [Bridge.map_comp_eq] at hswap
    calc
      _ = condMutualInfo (J0.map (fun z => (z.1.2.2.2, z.2.2.1, ((z.1.1, z.1.2.1), z.2.2.2)))) := hswap
      _ = I₂ px - condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.1), z.2.2.1, z.2.2.2))) := hs
  have hX1 : condMutualInfo (J0.map (fun z => (z.1.2.2.2, z.2.1, (z.1.2.2.1, z.1.1, z.2.2.2)))) =
      I₁ px - condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.2.1), z.2.1, z.2.2.2))) := by
    have hs := condMutualInfo_markov_sub ch1 PWVX
    dsimp only at hs
    change condMutualInfo ((genieAuxJoint ch1 PWVX Prod.snd).map
      (fun z => (z.1.2, z.2.1, (z.1.1, z.2.2)))) =
      _ - condMutualInfo ((genieAuxJoint ch1 PWVX Prod.snd).map
        (fun z => (z.1.1, z.2.1, z.2.2))) at hs
    rw [hPWVX_snd, ← hI₁_eq, ← hmWV1] at hs
    have hm := congrArg (ProbDist.map (fun z : ((W × V) × Bool) × (B₁ × C) =>
      (z.1.2, z.2.1, (z.1.1, z.2.2)))) (genieAuxJoint_project_reindex ch P
        (fun t => t.2.2.2) (fun t => (t.1, t.2.2.1)) (fun z => (z.1, z.2.2)))
    rw [Bridge.map_comp_eq] at hm
    change (J0.map (fun z => (z.1.2.2.2, z.2.1, ((z.1.1, z.1.2.2.1), z.2.2.2)))) =
      (genieAuxJoint ch1 PWVX Prod.snd).map (fun z => (z.1.2, z.2.1, (z.1.1, z.2.2))) at hm
    rw [← hm] at hs
    simp only [id] at hs
    have hswap := genieAuxJoint_conditioning_swap
        (J0.map (fun z => (z.1.2.2.2, z.2.1, ((z.1.1, z.1.2.2.1), z.2.2.2))))
    rw [Bridge.map_comp_eq] at hswap
    calc
      _ = condMutualInfo (J0.map (fun z => (z.1.2.2.2, z.2.1, ((z.1.1, z.1.2.2.1), z.2.2.2)))) := hswap
      _ = I₁ px - condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.2.1), z.2.1, z.2.2.2))) := hs
  -- Now substitute hWC, hU1, hV2, hX2, hX1 and hdW1..hdWV2, then apply convexComb_le_concaveEnv on U-fibers, V-fibers, W-fibers!
  have hPWU_marg (w : W) (x : Bool) : PWX.pmf (w, x) = ∑ u : U, PWUX.pmf ((w, u), x) :=
    genie_pmf_forget_label P (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.2) w x
  have hPWV_marg (w : W) (x : Bool) : PWX.pmf (w, x) = ∑ v : V, PWVX.pmf ((w, v), x) :=
    genie_pmf_forget_label P (fun t => t.1) (fun t => t.2.2.1) (fun t => t.2.2.2) w x
  have hU_le := genieFiber_le PWX PWUX hPWU_marg (fun r => I₂ r - I₁ r) hbdd_21
  have hV_le := genieFiber_le PWX PWVX hPWV_marg (fun r => I₁ r - I₂ r) hbdd_12
  -- Outer concave envelope over w : W
  have hW_outer :
      (∑ w : W, if hw : PWX.fst.pmf w = 0 then 0 else
        let qw : ProbDist Bool :=
          { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w
            nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _)
            sum_one := by rw [← Finset.sum_div]; exact div_self hw }
        PWX.fst.pmf w * ((lam / 2) * (I₁ qw - I₂ qw) +
          ((1 + lam) / 2) * concaveEnv (fun r => I₂ r - I₁ r) qw +
          ((1 - lam) / 2) * concaveEnv (fun r => I₁ r - I₂ r) qw)) ≤
      concaveEnv (fun q => (lam / 2) * (I₁ q - I₂ q) +
        ((1 + lam) / 2) * concaveEnv (fun r => I₂ r - I₁ r) q +
        ((1 - lam) / 2) * concaveEnv (fun r => I₁ r - I₂ r) q) px := by
    let row : W → ProbDist Bool := fun w =>
      if hw : PWX.fst.pmf w = 0 then px else
        { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w
          nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _)
          sum_one := by rw [← Finset.sum_div]; exact div_self hw }
    let e := Fintype.equivFin W
    let wt : Fin (Fintype.card W) → ℝ := fun j => PWX.fst.pmf (e.symm j)
    let qt : Fin (Fintype.card W) → ProbDist Bool := fun j => row (e.symm j)
    have hsum (g : ProbDist Bool → ℝ) :
        (∑ j, wt j * g (qt j)) = ∑ w : W, PWX.fst.pmf w * g (row w) :=
      Equiv.sum_comp e.symm (fun w => PWX.fst.pmf w * g (row w))
    have hcomb := convexComb_le_concaveEnv hbdd_out px wt qt
      (fun j => PWX.fst.nonneg _)
      ((Equiv.sum_comp e.symm (fun w => PWX.fst.pmf w)).trans PWX.fst.sum_one)
      (fun x => by
        rw [hsum (fun q => q.pmf x), ← hPWX_snd]
        change (∑ w, PWX.fst.pmf w * (row w).pmf x) = ∑ w, PWX.pmf (w, x)
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : PWX.fst.pmf w = 0
        · have hle := Finset.single_le_sum (fun x' _ => PWX.nonneg (w, x')) (Finset.mem_univ x)
          have hzero : PWX.pmf (w, x) = 0 := by
            change (∑ x', PWX.pmf (w, x')) = 0 at hw
            linarith [PWX.nonneg (w, x)]
          rw [hw, hzero, zero_mul]
        · simp only [row, dite_eq_right hw]
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ hw])
    rw [hsum (fun q => (lam / 2) * (I₁ q - I₂ q) +
      ((1 + lam) / 2) * concaveEnv (fun r => I₂ r - I₁ r) q +
      ((1 - lam) / 2) * concaveEnv (fun r => I₁ r - I₂ r) q)] at hcomb
    refine le_trans (le_of_eq ?_) hcomb
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : PWX.fst.pmf w = 0 <;> simp [row, hw]
  -- Algebraic assembly!
  have hsum_sub_U :
      (∑ wu : W × U, if hwu : PWUX.fst.pmf wu = 0 then 0 else
        PWUX.fst.pmf wu * (I₂ { pmf := fun x => PWUX.pmf (wu, x) / PWUX.fst.pmf wu, nonneg := fun x => div_nonneg (PWUX.nonneg _) (PWUX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwu } -
          I₁ { pmf := fun x => PWUX.pmf (wu, x) / PWUX.fst.pmf wu, nonneg := fun x => div_nonneg (PWUX.nonneg _) (PWUX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwu })) =
      (∑ wu : W × U, if hwu : PWUX.fst.pmf wu = 0 then 0 else PWUX.fst.pmf wu * I₂ { pmf := fun x => PWUX.pmf (wu, x) / PWUX.fst.pmf wu, nonneg := fun x => div_nonneg (PWUX.nonneg _) (PWUX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwu }) -
      (∑ wu : W × U, if hwu : PWUX.fst.pmf wu = 0 then 0 else PWUX.fst.pmf wu * I₁ { pmf := fun x => PWUX.pmf (wu, x) / PWUX.fst.pmf wu, nonneg := fun x => div_nonneg (PWUX.nonneg _) (PWUX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwu }) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun wu _ => by by_cases hwu : PWUX.fst.pmf wu = 0 <;> simp [hwu]; ring
  have hsum_sub_V :
      (∑ wv : W × V, if hwv : PWVX.fst.pmf wv = 0 then 0 else
        PWVX.fst.pmf wv * (I₁ { pmf := fun x => PWVX.pmf (wv, x) / PWVX.fst.pmf wv, nonneg := fun x => div_nonneg (PWVX.nonneg _) (PWVX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwv } -
          I₂ { pmf := fun x => PWVX.pmf (wv, x) / PWVX.fst.pmf wv, nonneg := fun x => div_nonneg (PWVX.nonneg _) (PWVX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwv })) =
      (∑ wv : W × V, if hwv : PWVX.fst.pmf wv = 0 then 0 else PWVX.fst.pmf wv * I₁ { pmf := fun x => PWVX.pmf (wv, x) / PWVX.fst.pmf wv, nonneg := fun x => div_nonneg (PWVX.nonneg _) (PWVX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwv }) -
      (∑ wv : W × V, if hwv : PWVX.fst.pmf wv = 0 then 0 else PWVX.fst.pmf wv * I₂ { pmf := fun x => PWVX.pmf (wv, x) / PWVX.fst.pmf wv, nonneg := fun x => div_nonneg (PWVX.nonneg _) (PWVX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hwv }) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun wv _ => by by_cases hwv : PWVX.fst.pmf wv = 0 <;> simp [hwv]; ring
  have hsum_W_comb :
      (lam / 2) * ((∑ w : W, if hw : PWX.fst.pmf w = 0 then 0 else PWX.fst.pmf w * I₁ { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w, nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hw }) -
        (∑ w : W, if hw : PWX.fst.pmf w = 0 then 0 else PWX.fst.pmf w * I₂ { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w, nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hw })) +
      ((1 + lam) / 2) * (∑ w : W, if hw : PWX.fst.pmf w = 0 then 0 else PWX.fst.pmf w * concaveEnv (fun r => I₂ r - I₁ r) { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w, nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hw }) +
      ((1 - lam) / 2) * (∑ w : W, if hw : PWX.fst.pmf w = 0 then 0 else PWX.fst.pmf w * concaveEnv (fun r => I₁ r - I₂ r) { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w, nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hw }) =
      ∑ w : W, if hw : PWX.fst.pmf w = 0 then 0 else
        let qw : ProbDist Bool := { pmf := fun x => PWX.pmf (w, x) / PWX.fst.pmf w, nonneg := fun x => div_nonneg (PWX.nonneg _) (PWX.fst.nonneg _), sum_one := by rw [← Finset.sum_div]; exact div_self hw }
        PWX.fst.pmf w * ((lam / 2) * (I₁ qw - I₂ qw) + ((1 + lam) / 2) * concaveEnv (fun r => I₂ r - I₁ r) qw + ((1 - lam) / 2) * concaveEnv (fun r => I₁ r - I₂ r) qw) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by by_cases hw : PWX.fst.pmf w = 0 <;> simp [hw]; ring
  change condMutualInfo (J0.map (fun z => (z.1.1, z.2.1, z.2.2.2))) + _ = I₁ px at hdW1
  change condMutualInfo (J0.map (fun z => (z.1.1, z.2.2.1, z.2.2.2))) + _ = I₂ px at hdW2
  change condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.1), z.2.1, z.2.2.2))) + _ = I₁ px at hdWU1
  change condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.1), z.2.2.1, z.2.2.2))) + _ = I₂ px at hdWU2
  change condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.2.1), z.2.1, z.2.2.2))) + _ = I₁ px at hdWV1
  change condMutualInfo (J0.map (fun z => ((z.1.1, z.1.2.2.1), z.2.2.1, z.2.2.2))) + _ = I₂ px at hdWV2
  rw [hWC, hU1, hV2, hX2, hX1,
    eq_sub_of_add_eq hdW1, eq_sub_of_add_eq hdW2, eq_sub_of_add_eq hdWU1,
    eq_sub_of_add_eq hdWU2, eq_sub_of_add_eq hdWV1, eq_sub_of_add_eq hdWV2]
  have h1 := mul_le_mul_of_nonneg_left hU_le (show 0 ≤ (1 + lam) / 2 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hV_le (show 0 ≤ (1 - lam) / 2 by linarith)
  rw [hsum_sub_U] at h1
  rw [hsum_sub_V] at h2
  linarith only [h1, h2, hsum_W_comb, hW_outer]

/-- The binary genie used in Proposition 3. Its probability of revealing `0` is `113/128`
when `Y = 0`, and zero when `Y = 1`. -/
noncomputable def gnBsscGenieRow (y j : Bool) : ℝ :=
  if j then 1 - (if y then 0 else 113 / 128) else if y then 0 else 113 / 128

/-- The coupled law used by the exact-integer certificate in `run_task3`. The fourth output
is the skew mirror of the third. The auxiliary outputs use independent coin flips after
conditioning on `(Y, Z)`. -/
noncomputable def gnBsscGenie : DMC Bool (Bool × Bool × Bool × Bool) where
  trans x o := InfoTheory.binarySkewSymmetricBC.trans x (o.1, o.2.1) *
    gnBsscGenieRow o.1 o.2.2.1 * gnBsscGenieRow (!o.2.1) (!o.2.2.2)
  nonneg x o := by
    rcases o with ⟨y, z, j, jhat⟩
    cases x <;> cases y <;> cases z <;> cases j <;> cases jhat <;>
      norm_num [gnBsscGenieRow, InfoTheory.binarySkewSymmetricBC]
  sum_one x := by
    cases x <;>
      norm_num [gnBsscGenieRow, InfoTheory.binarySkewSymmetricBC,
        Fintype.sum_prod_type, Fintype.sum_bool]

/-- Marginalizing the genie outputs recovers the broadcast channel exactly. -/
theorem gnBsscGenie_marginal (x y z : Bool) :
    ∑ j : Bool, ∑ jhat : Bool, gnBsscGenie.trans x (y, z, j, jhat) =
      InfoTheory.binarySkewSymmetricBC.trans x (y, z) := by
  cases x <;> cases y <;> cases z <;>
    norm_num [gnBsscGenie, gnBsscGenieRow, InfoTheory.binarySkewSymmetricBC, Fintype.sum_bool]

/-- Exact joint skew symmetry, including complementation and interchange of both genie outputs. -/
theorem gnBsscGenie_skew (x y z j jhat : Bool) :
    gnBsscGenie.trans (!x) (!z, !y, !jhat, !j) = gnBsscGenie.trans x (y, z, j, jhat) := by
  cases x <;> cases y <;> cases z <;> cases j <;> cases jhat <;>
    norm_num [gnBsscGenie, gnBsscGenieRow, InfoTheory.binarySkewSymmetricBC]

private def genieBoolNot : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private lemma genie_pmf_map_equiv {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (b : B) : (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · rw [if_pos (e.apply_symm_apply b)]
  · intro a _ ha
    rw [if_neg (fun h => ha (e.injective (h.trans (e.apply_symm_apply b).symm)))]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma genieCMI_rows {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (W : DMC X (A × B)) (p : ProbDist X) :
    condMutualInfo ((W.joint p).map (fun xy => (xy.2.1, xy.2.2, xy.1))) =
      ∑ x, p.pmf x * mutualInfo (dmcRow W x) := by
  let WA := genieProject W Prod.fst
  let WB := genieProject W Prod.snd
  let J := W.joint p
  have hA : shannonEntropy (J.map (fun xy => (xy.2.1, xy.1))) = shannonEntropy (WA.joint p) := by
    rw [show WA.joint p = J.map (fun xy => (xy.1, xy.2.1)) from genieProject_joint W Prod.fst p]
    exact Known.Certificates.BroadcastChannelThreeReceivers.ent_congr J _ _ (Equiv.prodComm X A)
      (fun _ => rfl)
  have hB : shannonEntropy (J.map (fun xy => (xy.2.2, xy.1))) = shannonEntropy (WB.joint p) := by
    rw [show WB.joint p = J.map (fun xy => (xy.1, xy.2.2)) from genieProject_joint W Prod.snd p]
    exact Known.Certificates.BroadcastChannelThreeReceivers.ent_congr J _ _ (Equiv.prodComm X B)
      (fun _ => rfl)
  have hAB : shannonEntropy (J.map (fun xy => (xy.2.1, xy.2.2, xy.1))) = shannonEntropy J := by
    let e : (X × (A × B)) ≃ (A × B × X) :=
      { toFun := fun xy => (xy.2.1, xy.2.2, xy.1)
        invFun := fun abx => (abx.2.2, abx.1, abx.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact shannonEntropy_map_equiv e J
  have hX : J.map (fun xy => xy.1) = p := (map_fst_eq_fst J).trans (dmc_joint_fst W p)
  change condMutualInfo (J.map (fun xy => (xy.2.1, xy.2.2, xy.1))) = _
  unfold condMutualInfo
  simp only [Bridge.map_comp_eq, Function.comp_def]
  rw [hA, hB, hAB, hX, dmc_joint_shannonEntropy, dmc_joint_shannonEntropy,
    show J = W.joint p from rfl, dmc_joint_shannonEntropy]
  have ha (x : X) : dmcRow WA x = (dmcRow W x).fst := map_fst_eq_fst _
  have hb (x : X) : dmcRow WB x = (dmcRow W x).snd := map_snd_eq_snd _
  simp only [ha, hb, mutualInfo]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma genieDmc_entropy_mix_half {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p q : ProbDist X) :
    (1 / 2 : ℝ) * W.mutualInfo p + (1 / 2 : ℝ) * W.mutualInfo q ≤
      W.mutualInfo (ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p q) := by
  let r := ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p q
  have hmix : (W.joint r).snd =
      ProbDist.mix (1 / 2) (by norm_num) (by norm_num) (W.joint p).snd (W.joint q).snd := by
    refine probDist_eq_of_pmf_eq fun y => ?_
    simp only [Known.joint_snd_pmf, ProbDist.mix, r]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hent :
      (1 / 2 : ℝ) * shannonEntropy (W.joint p).snd + (1 / 2 : ℝ) * shannonEntropy (W.joint q).snd ≤
        shannonEntropy (W.joint r).snd := by
    rw [hmix]
    convert shannonEntropy_concave (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (W.joint p).snd (W.joint q).snd using 2
    exact probDist_eq_of_pmf_eq fun _ => by norm_num [ProbDist.mix]
  rw [Known.mutualInfo_eq_entropy_output_sub, Known.mutualInfo_eq_entropy_output_sub,
    Known.mutualInfo_eq_entropy_output_sub]
  change _ ≤ shannonEntropy (W.joint r).snd - _
  have hsum : (∑ x, r.pmf x * ∑ y, negPLogP (W.trans x y)) =
      (1 / 2 : ℝ) * (∑ x, p.pmf x * ∑ y, negPLogP (W.trans x y)) +
      (1 / 2 : ℝ) * (∑ x, q.pmf x * ∑ y, negPLogP (W.trans x y)) := by
    simp only [r, ProbDist.mix, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  linarith

private lemma genieUniform_half (p : ProbDist Bool) :
    ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p (p.map genieBoolNot) = ProbDist.uniform := by
  refine probDist_eq_of_pmf_eq fun b => ?_
  have hs : p.pmf false + p.pmf true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using p.sum_one
  change (1 / 2 : ℝ) * p.pmf b + (1 - 1 / 2) * (p.map genieBoolNot).pmf b = 1 / 2
  rw [genie_pmf_map_equiv]
  cases b
  · change (1 / 2 : ℝ) * p.pmf false + (1 - 1 / 2) * p.pmf true = 1 / 2
    linarith
  · change (1 / 2 : ℝ) * p.pmf true + (1 - 1 / 2) * p.pmf false = 1 / 2
    linarith

/-- The right-hand side of the genie bound in `eq:gn_thm8_env`. -/
noncomputable def gnThm8Value {Y Z J Jhat : Type*}
    [Fintype Y] [Fintype Z] [Fintype J] [Fintype Jhat]
    (W_genie : DMC Bool (Y × Z × J × Jhat)) (lam : ℝ) : ℝ :=
  let I_Y_gJ := fun q : ProbDist Bool => condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.1, z.2.2.2.1)))
  let I_Jhat_gJ := fun q : ProbDist Bool => condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.2.2, z.2.2.2.1)))
  let I_Z_gJhat := fun q : ProbDist Bool => condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2.2)))
  let I_XJhat_J := fun q : ProbDist Bool => mutualInfo ((W_genie.joint q).map (fun z => ((z.1, z.2.2.2.2), z.2.2.2.1)))
  let I_XJ_Jhat := fun q : ProbDist Bool => mutualInfo ((W_genie.joint q).map (fun z => ((z.1, z.2.2.2.1), z.2.2.2.2)))
  (1 / 2 : ℝ) * (I_XJhat_J ProbDist.uniform + I_Y_gJ ProbDist.uniform +
      I_Z_gJhat ProbDist.uniform + I_XJ_Jhat ProbDist.uniform) +
    2 * concaveEnv (fun q => (lam / 2) * (I_Y_gJ q - I_Jhat_gJ q) +
      ((1 + lam) / 2) * concaveEnv (fun r => I_Jhat_gJ r - I_Y_gJ r) q +
      ((1 - lam) / 2) * concaveEnv (fun r => I_Y_gJ r - I_Jhat_gJ r) q) ProbDist.uniform

set_option maxHeartbeats 1200000 in
/-- **Proposition 3 (`prop:gn_thm8`), full derivation of `eq:gn_thm8_env` from `GohariNair22Thm8`:**
Given `GohariNair22Thm8 W W_genie` for a binary-input DMBC `W` and skew-symmetric genie channel
`W_genie : DMC Bool (Y × Z × J × Jhat)` and any `λ ∈ [0, 1]`, every `(R₁, R₂) ∈ bcCapacityRegion W`
satisfies the concave-envelope bound `eq:gn_thm8_env` evaluated at `ProbDist.uniform`. -/
theorem gn_thm8_outer_bound {Y Z J Jhat : Type*}
    [Fintype Y] [Fintype Z] [Fintype J] [Fintype Jhat]
    (W : BroadcastChannel Bool Y Z)
    (W_genie : DMC Bool (Y × Z × J × Jhat))
    (hGN : GohariNair22Thm8 W W_genie)
    -- Single-letter genie functionals on ProbDist Bool
    (hskew_Y : ∀ q : ProbDist Bool,
      condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2.2))) =
      condMutualInfo ((W_genie.joint (q.map Bool.not)).map (fun z => (z.1, z.2.1, z.2.2.2.1))))
    (hskew_J : ∀ q : ProbDist Bool,
      condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2))) =
      condMutualInfo ((W_genie.joint (q.map Bool.not)).map (fun z => (z.1, z.2.2.2.2, z.2.2.2.1))))
    (hskew_lin : ∀ q : ProbDist Bool,
      mutualInfo ((W_genie.joint q).map (fun z => ((z.1, z.2.2.2.2), z.2.2.2.1))) =
      mutualInfo ((W_genie.joint (q.map Bool.not)).map (fun z => ((z.1, z.2.2.2.1), z.2.2.2.2))))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (p : ℝ × ℝ) (hp : p ∈ bcCapacityRegion W) :
    p.1 + p.2 ≤ gnThm8Value W_genie lam := by
  classical
  unfold gnThm8Value
  let I_Y_gJ := fun q : ProbDist Bool => condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.1, z.2.2.2.1)))
  let I_Jhat_gJ := fun q : ProbDist Bool => condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.2.2, z.2.2.2.1)))
  let I_Z_gJhat := fun q : ProbDist Bool => condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2.2)))
  let I_XJhat_J := fun q : ProbDist Bool => mutualInfo ((W_genie.joint q).map (fun z => ((z.1, z.2.2.2.2), z.2.2.2.1)))
  let I_XJ_Jhat := fun q : ProbDist Bool => mutualInfo ((W_genie.joint q).map (fun z => ((z.1, z.2.2.2.1), z.2.2.2.2)))
  change p.1 + p.2 ≤
    (1 / 2 : ℝ) * (I_XJhat_J ProbDist.uniform + I_Y_gJ ProbDist.uniform +
      I_Z_gJhat ProbDist.uniform + I_XJ_Jhat ProbDist.uniform) +
    2 * concaveEnv (fun q => (lam / 2) * (I_Y_gJ q - I_Jhat_gJ q) +
      ((1 + lam) / 2) * concaveEnv (fun r => I_Jhat_gJ r - I_Y_gJ r) q +
      ((1 - lam) / 2) * concaveEnv (fun r => I_Y_gJ r - I_Jhat_gJ r) q) ProbDist.uniform
  obtain ⟨kWa, kUa, kVa, kWb, kUb, kVb, P_a, P_b, hpx_eq, h31f, h31g⟩ := hGN.sum_rate_bound p hp
  set px : ProbDist Bool := P_a.map (fun t => t.2.2.2)
  -- Step 1: Apply gn_thm8_lambda_avg and upper-bound m0 by arithmetic mean
  let Ja := genieAuxJoint W_genie P_a (fun z => z.2.2.2)
  let Jb := genieAuxJoint W_genie P_b (fun z => z.2.2.2)
  let m₁ := mutualInfo (Jb.map (fun z => ((z.1.1, z.2.2.2.2), z.2.2.2.1))) +
    condMutualInfo (Ja.map (fun z => (z.1.1, z.2.1, z.2.2.2.1)))
  let m₂ := condMutualInfo (Jb.map (fun z => (z.1.1, z.2.2.1, z.2.2.2.2))) +
    mutualInfo (Ja.map (fun z => ((z.1.1, z.2.2.2.1), z.2.2.2.2)))
  have hmavg : min m₁ m₂ ≤ (m₁ + m₂) / 2 := by
    linarith [min_le_left m₁ m₂, min_le_right m₁ m₂]
  have havg := gn_thm8_lambda_avg hlam0 hlam1 h31f h31g
  -- Note: for any q, 0 ≤ I_Y_gJ q ≤ 1, 0 ≤ I_Jhat_gJ q ≤ 1, etc. (since X : Bool has H(X) ≤ 1)
  -- Concavity of the linear term L(q) = I(X, Ĵ; J) + I(X; Y | J) via gn_thm8_concavity_identity:
  -- I(X, Ĵ; J) + I(X; Y | J) = I(X; Y, J) + I(Ĵ; J | X)
  have hlin_conc : ∀ q : ProbDist Bool,
      (1 / 2 : ℝ) * (I_XJhat_J q + I_Y_gJ q) +
      (1 / 2 : ℝ) * (I_XJhat_J (q.map Bool.not) + I_Y_gJ (q.map Bool.not)) ≤
      I_XJhat_J ProbDist.uniform + I_Y_gJ ProbDist.uniform := by
    intro q
    have hid : ∀ r : ProbDist Bool, I_XJhat_J r + I_Y_gJ r =
        mutualInfo ((W_genie.joint r).map (fun z => (z.1, (z.2.1, z.2.2.2.1)))) +
        condMutualInfo ((W_genie.joint r).map (fun z => (z.2.2.2.2, z.2.2.2.1, z.1))) := fun r => by
      have h := gn_thm8_concavity_identity ((W_genie.joint r).map (fun z => (z.1, z.2.1, z.2.2.2.1, z.2.2.2.2)))
      simpa [Bridge.map_comp_eq, Function.comp_def, I_XJhat_J, I_Y_gJ] using h
    rw [hid q, hid (q.map Bool.not), hid ProbDist.uniform]
    let WYJ := genieProject W_genie (fun z => (z.1, z.2.2.1))
    let WJJ := genieProject W_genie (fun z => (z.2.2.2, z.2.2.1))
    have hmi (r : ProbDist Bool) :
        mutualInfo ((W_genie.joint r).map (fun z => (z.1, (z.2.1, z.2.2.2.1)))) =
          WYJ.mutualInfo r := congrArg mutualInfo (genieProject_joint W_genie (fun z => (z.1, z.2.2.1)) r).symm
    have hci (r : ProbDist Bool) :
        condMutualInfo ((W_genie.joint r).map (fun z => (z.2.2.2.2, z.2.2.2.1, z.1))) =
          ∑ x, r.pmf x * mutualInfo (dmcRow WJJ x) := by
      rw [← genieCMI_rows WJJ r, genieProject_joint, Bridge.map_comp_eq]
      rfl
    simp only [hmi, hci]
    have hmix : ProbDist.mix (1 / 2) (by norm_num) (by norm_num) q (q.map Bool.not) =
        ProbDist.uniform := genieUniform_half q
    have hMI := genieDmc_entropy_mix_half WYJ q (q.map Bool.not)
    rw [hmix] at hMI
    have hlin :
        (1 / 2 : ℝ) * (∑ x : Bool, q.pmf x * mutualInfo (dmcRow WJJ x)) +
          (1 / 2 : ℝ) * (∑ x : Bool, (q.map Bool.not).pmf x * mutualInfo (dmcRow WJJ x)) =
          ∑ x : Bool, (ProbDist.uniform : ProbDist Bool).pmf x * mutualInfo (dmcRow WJJ x) := by
      rw [← hmix, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ProbDist.mix]
      ring
    linarith
  -- Step 2: Apply gn_thm8_fiber_bound to the W_a-side (Y, Ĵ, J) and the W_b-side (Z, J, Ĵ)!
  let chA := genieProject W_genie (fun z => (z.1, z.2.2.2, z.2.2.1))
  let chB := genieProject W_genie (fun z => (z.2.1, z.2.2.1, z.2.2.2))
  let swapB : (Fin kWb × Fin kUb × Fin kVb × Bool) ≃ (Fin kWb × Fin kVb × Fin kUb × Bool) :=
    { toFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
      invFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let P_b' := P_b.map swapB
  have hpx_b' : P_b'.map (fun t => t.2.2.2) = P_b.map (fun t => t.2.2.2) := by
    rw [Bridge.map_comp_eq] <;> rfl
  have hA := gn_thm8_fiber_bound chA P_a hlam0 hlam1
  -- The published Z arm uses V_b in the first branch of the fiber lemma.
  have hB := gn_thm8_fiber_bound chB P_b' hlam0 hlam1
  dsimp only at hA hB
  -- Match chA functionals to I_Y_gJ, I_Jhat_gJ, I_XJ_Jhat, and chB functionals to I_Z_gJhat, I_J_gJhat, I_XJhat_J
  have hchA_joint : ∀ q : ProbDist Bool,
      (chA.joint q).map (fun z => (z.1, z.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.1, z.2.2.2.1)) ∧
      (chA.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.2.2.2, z.2.2.2.1)) ∧
      (chA.joint q).map (fun z => ((z.1, z.2.2.2), z.2.2.1)) = (W_genie.joint q).map (fun z => ((z.1, z.2.2.2.1), z.2.2.2.2)) := by
    intro q
    simp only [chA, genieProject_joint, Bridge.map_comp_eq, Function.comp_def, and_self]
  have hchB_joint : ∀ q : ProbDist Bool,
      (chB.joint q).map (fun z => (z.1, z.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2.2)) ∧
      (chB.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2)) ∧
      (chB.joint q).map (fun z => ((z.1, z.2.2.2), z.2.2.1)) = (W_genie.joint q).map (fun z => ((z.1, z.2.2.2.2), z.2.2.2.1)) := by
    intro q
    simp only [chB, genieProject_joint, Bridge.map_comp_eq, Function.comp_def, and_self]
  -- Match the W_genie-based J_a and J_b in havg to the chA-based and chB-based J0 in hA and hB
  have hJa_match :
      ({ pmf := fun z => P_a.pmf z.1 * W_genie.trans z.1.2.2.2 z.2
         nonneg := fun z => mul_nonneg (P_a.nonneg z.1) (W_genie.nonneg z.1.2.2.2 z.2)
         sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, W_genie.sum_one, mul_one, P_a.sum_one] } :
        ProbDist ((Fin kWa × Fin kUa × Fin kVa × Bool) × (Y × Z × J × Jhat))).map
        (fun z => (z.1, (z.2.1, z.2.2.2.2, z.2.2.2.1))) =
      { pmf := fun z => P_a.pmf z.1 * chA.trans z.1.2.2.2 z.2
        nonneg := fun z => mul_nonneg (P_a.nonneg z.1) (chA.nonneg z.1.2.2.2 z.2)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, chA.sum_one, mul_one, P_a.sum_one] } := genieAuxJoint_project W_genie P_a (fun t => t.2.2.2) (fun z => (z.1, z.2.2.2, z.2.2.1))
  have hJb_match :
      ({ pmf := fun z => P_b.pmf z.1 * W_genie.trans z.1.2.2.2 z.2
         nonneg := fun z => mul_nonneg (P_b.nonneg z.1) (W_genie.nonneg z.1.2.2.2 z.2)
         sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, W_genie.sum_one, mul_one, P_b.sum_one] } :
        ProbDist ((Fin kWb × Fin kUb × Fin kVb × Bool) × (Y × Z × J × Jhat))).map
        (fun z => (z.1, (z.2.2.1, z.2.2.2.1, z.2.2.2.2))) =
      { pmf := fun z => P_b.pmf z.1 * chB.trans z.1.2.2.2 z.2
        nonneg := fun z => mul_nonneg (P_b.nonneg z.1) (chB.nonneg z.1.2.2.2 z.2)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, chB.sum_one, mul_one, P_b.sum_one] } := genieAuxJoint_project W_genie P_b (fun t => t.2.2.2) (fun z => (z.2.1, z.2.2.1, z.2.2.2))
  have hJb_swap_match :
      (({ pmf := fun z => P_b.pmf z.1 * W_genie.trans z.1.2.2.2 z.2
          nonneg := fun z => mul_nonneg (P_b.nonneg z.1) (W_genie.nonneg z.1.2.2.2 z.2)
          sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, W_genie.sum_one, mul_one, P_b.sum_one] } :
        ProbDist ((Fin kWb × Fin kUb × Fin kVb × Bool) × (Y × Z × J × Jhat))).map
        (fun z => (z.1, (z.2.2.1, z.2.2.2.1, z.2.2.2.2)))).map
        (Equiv.prodCongr swapB (Equiv.refl (Z × J × Jhat))) =
      { pmf := fun z => P_b'.pmf z.1 * chB.trans z.1.2.2.2 z.2
        nonneg := fun z => mul_nonneg (P_b'.nonneg z.1) (chB.nonneg z.1.2.2.2 z.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, chB.sum_one, mul_one, P_b'.sum_one] } := by
    rw [hJb_match]
    refine probDist_eq_of_pmf_eq fun ⟨t, z⟩ => ?_
    rw [genie_pmf_map_equiv]
    change P_b.pmf (swapB.symm t) * chB.trans (swapB.symm t).2.2.2 z =
      (P_b.map swapB).pmf t * chB.trans t.2.2.2 z
    rw [genie_pmf_map_equiv]
    rfl
  rw [← hJa_match] at hA
  rw [← hJb_swap_match, hpx_b'] at hB
  simp only [Bridge.map_comp_eq, Function.comp_def, Equiv.prodCongr_apply,
    Equiv.refl_apply, swapB, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd] at hA hB
  have hA_fn : ∀ q, (chA.joint q).map (fun z => (z.1, z.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.1, z.2.2.2.1)) := fun q => (hchA_joint q).1
  have hA_fn2 : ∀ q, (chA.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.2.2.2, z.2.2.2.1)) := fun q => (hchA_joint q).2.1
  have hA_fn3 : ∀ q, (chA.joint q).map (fun z => ((z.1, z.2.2.2), z.2.2.1)) = (W_genie.joint q).map (fun z => ((z.1, z.2.2.2.1), z.2.2.2.2)) := fun q => (hchA_joint q).2.2
  have hB_fn : ∀ q, (chB.joint q).map (fun z => (z.1, z.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2.2)) := fun q => (hchB_joint q).1
  have hB_fn2 : ∀ q, (chB.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2)) = (W_genie.joint q).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2)) := fun q => (hchB_joint q).2.1
  have hB_fn3 : ∀ q, (chB.joint q).map (fun z => ((z.1, z.2.2.2), z.2.2.1)) = (W_genie.joint q).map (fun z => ((z.1, z.2.2.2.2), z.2.2.2.1)) := fun q => (hchB_joint q).2.2
  simp_rw [hA_fn, hA_fn2, hA_fn3] at hA
  simp_rw [hB_fn, hB_fn2, hB_fn3] at hB
  rw [← hpx_eq] at hB
  -- Step 3: Skew-symmetry collapses the sum of the two halves to ProbDist.uniform!
  let flipBool : Bool ≃ Bool := genieBoolNot
  have hnot_eq : ∀ q : ProbDist Bool, q.map flipBool = q.map Bool.not := fun _ => rfl
  have hnot_unif : (ProbDist.uniform : ProbDist Bool).map flipBool = ProbDist.uniform :=
    probDist_eq_of_pmf_eq fun b => by
      rw [genie_pmf_map_equiv]
      rfl
  have hB_env_eq :
      concaveEnv (fun q => (lam / 2) * (I_Z_gJhat q - condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2)))) +
        ((1 + lam) / 2) * concaveEnv (fun r => condMutualInfo ((W_genie.joint r).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2))) - I_Z_gJhat r) q +
        ((1 - lam) / 2) * concaveEnv (fun r => I_Z_gJhat r - condMutualInfo ((W_genie.joint r).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2)))) q) px =
      concaveEnv (fun q => (lam / 2) * (I_Y_gJ q - I_Jhat_gJ q) +
        ((1 + lam) / 2) * concaveEnv (fun r => I_Jhat_gJ r - I_Y_gJ r) q +
        ((1 - lam) / 2) * concaveEnv (fun r => I_Y_gJ r - I_Jhat_gJ r) q) (px.map flipBool) := by
    have hfun : (fun q => (lam / 2) * (I_Z_gJhat q - condMutualInfo ((W_genie.joint q).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2)))) +
          ((1 + lam) / 2) * concaveEnv (fun r => condMutualInfo ((W_genie.joint r).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2))) - I_Z_gJhat r) q +
          ((1 - lam) / 2) * concaveEnv (fun r => I_Z_gJhat r - condMutualInfo ((W_genie.joint r).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2)))) q) =
        fun q => ((lam / 2) * (I_Y_gJ (q.map flipBool) - I_Jhat_gJ (q.map flipBool)) +
          ((1 + lam) / 2) * concaveEnv (fun r => I_Jhat_gJ r - I_Y_gJ r) (q.map flipBool) +
          ((1 - lam) / 2) * concaveEnv (fun r => I_Y_gJ r - I_Jhat_gJ r) (q.map flipBool)) := by
      funext q
      rw [← concaveEnv_map_equiv flipBool (fun r => I_Jhat_gJ r - I_Y_gJ r) q,
          ← concaveEnv_map_equiv flipBool (fun r => I_Y_gJ r - I_Jhat_gJ r) q]
      simp_rw [I_Z_gJhat, I_Y_gJ, I_Jhat_gJ, hnot_eq, hskew_Y, hskew_J]
    rw [hfun, concaveEnv_map_equiv flipBool
      (fun q => (lam / 2) * (I_Y_gJ q - I_Jhat_gJ q) +
        ((1 + lam) / 2) * concaveEnv (fun r => I_Jhat_gJ r - I_Y_gJ r) q +
        ((1 - lam) / 2) * concaveEnv (fun r => I_Y_gJ r - I_Jhat_gJ r) q) px]
  have hmix_unif : ProbDist.mix (1 / 2) (by norm_num) (by norm_num) px (px.map flipBool) =
      ProbDist.uniform := genieUniform_half px
  have hbdd_env : BddAbove (Set.range (fun q : ProbDist Bool => (lam / 2) * (I_Y_gJ q - I_Jhat_gJ q) +
      ((1 + lam) / 2) * concaveEnv (fun r => I_Jhat_gJ r - I_Y_gJ r) q +
      ((1 - lam) / 2) * concaveEnv (fun r => I_Y_gJ r - I_Jhat_gJ r) q)) := by
    have h1 (r : ProbDist Bool) : I_Jhat_gJ r - I_Y_gJ r ≤ 1 :=
      (sub_le_self _ (Bridge.condMutualInfo_nonneg _)).trans (genieCondMutualInfo_le_one _)
    have h2 (r : ProbDist Bool) : I_Y_gJ r - I_Jhat_gJ r ≤ 1 :=
      (sub_le_self _ (Bridge.condMutualInfo_nonneg _)).trans (genieCondMutualInfo_le_one _)
    refine ⟨lam / 2 + (1 + lam) / 2 + (1 - lam) / 2, ?_⟩
    rintro _ ⟨r, rfl⟩
    have h3 := mul_le_mul_of_nonneg_left (h2 r) (show 0 ≤ lam / 2 by linarith)
    have h4 := mul_le_mul_of_nonneg_left (concaveEnv_le_const h1 r) (show 0 ≤ (1 + lam) / 2 by linarith)
    have h5 := mul_le_mul_of_nonneg_left (concaveEnv_le_const h2 r) (show 0 ≤ (1 - lam) / 2 by linarith)
    simpa only [mul_one] using add_le_add (add_le_add h3 h4) h5
  have henv_conc := concaveEnv_concave hbdd_env (α := 1 / 2) (by norm_num) (by norm_num) px (px.map flipBool)
  rw [hmix_unif] at henv_conc
  have hlin_px := hlin_conc px
  have hskew_Z : I_Z_gJhat px = I_Y_gJ (px.map Bool.not) := hskew_Y px
  have hskew_L : I_XJhat_J px = I_XJ_Jhat (px.map Bool.not) := hskew_lin px
  have hskew_L2 : I_XJ_Jhat px = I_XJhat_J (px.map Bool.not) := by
    have := hskew_lin (px.map Bool.not)
    have hnn : (px.map Bool.not).map Bool.not = px := by
      rw [Bridge.map_comp_eq]
      refine probDist_eq_of_pmf_eq fun b => ?_
      unfold ProbDist.map; dsimp only [Function.comp_def]
      rw [Finset.sum_eq_single b]; · simp
      · intro x _ hx; simp [hx]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hnn] at this; exact this.symm
  have hskew_Zu : I_Z_gJhat ProbDist.uniform = I_Y_gJ ProbDist.uniform := by
    have h := hskew_Y ProbDist.uniform
    rw [← hnot_eq, hnot_unif] at h
    exact h
  have hskew_Lu : I_XJhat_J ProbDist.uniform = I_XJ_Jhat ProbDist.uniform := by
    have h := hskew_lin ProbDist.uniform
    rw [← hnot_eq, hnot_unif] at h
    exact h
  rw [hB_env_eq] at hB
  simp only [I_Y_gJ, I_Jhat_gJ, I_Z_gJhat, I_XJhat_J, I_XJ_Jhat, px, hnot_eq]
    at hA hB hlin_px henv_conc hskew_Z hskew_L2 hskew_Zu hskew_Lu ⊢
  dsimp only [m₁, m₂, Ja, Jb, genieAuxJoint] at hmavg
  linarith only [havg, hmavg, hA, hB, hlin_px, henv_conc, hskew_Z, hskew_L2, hskew_Zu, hskew_Lu]

/-- A skew-symmetric genie joint law on the BSSC supplies the printed arbitrary-genie bound. -/
theorem bsscSumCapacity_le_skew_genie {J Jhat : Type*} [Fintype J] [Fintype Jhat]
    (W : DMC Bool (Bool × Bool × J × Jhat)) (flip : J ≃ Jhat)
    (hW : ∀ x y z j jhat, W.trans (!x) (!z, !y, flip.symm jhat, flip j) =
      W.trans x (y, z, j, jhat))
    (hGN : GohariNair22Thm8 binarySkewSymmetricBC W)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤ gnThm8Value W lam := by
  let E : (Bool × (Bool × Bool × J × Jhat)) ≃ (Bool × (Bool × Bool × J × Jhat)) :=
    { toFun := fun t => (!t.1, !t.2.2.1, !t.2.1, flip.symm t.2.2.2.2, flip t.2.2.2.1)
      invFun := fun t => (!t.1, !t.2.2.1, !t.2.1, flip.symm t.2.2.2.2, flip t.2.2.2.1)
      left_inv := fun ⟨x, y, z, j, jhat⟩ => by simp
      right_inv := fun ⟨x, y, z, j, jhat⟩ => by simp }
  have hflip (q : ProbDist Bool) : W.joint (q.map Bool.not) = (W.joint q).map E := by
    refine probDist_eq_of_pmf_eq fun ⟨x, y, z, j, jhat⟩ => ?_
    rw [genie_pmf_map_equiv]
    change (q.map genieBoolNot).pmf x * W.trans x (y, z, j, jhat) =
      q.pmf (!x) * W.trans (!x) (!z, !y, flip.symm jhat, flip j)
    rw [genie_pmf_map_equiv, hW]
    rfl
  have hY (q : ProbDist Bool) :
      condMutualInfo ((W.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2.2))) =
      condMutualInfo ((W.joint (q.map Bool.not)).map (fun z => (z.1, z.2.1, z.2.2.2.1))) := by
    rw [hflip, Bridge.map_comp_eq]
    have h := condMutualInfo_map_equiv ((W.joint q).map (fun z => (z.1, z.2.2.1, z.2.2.2.2)))
      genieBoolNot genieBoolNot flip.symm
    rw [Bridge.map_comp_eq] at h
    exact h.symm
  have hJ (q : ProbDist Bool) :
      condMutualInfo ((W.joint q).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2))) =
      condMutualInfo ((W.joint (q.map Bool.not)).map (fun z => (z.1, z.2.2.2.2, z.2.2.2.1))) := by
    rw [hflip, Bridge.map_comp_eq]
    have h := condMutualInfo_map_equiv ((W.joint q).map (fun z => (z.1, z.2.2.2.1, z.2.2.2.2)))
      genieBoolNot flip flip.symm
    rw [Bridge.map_comp_eq] at h
    exact h.symm
  have hlin (q : ProbDist Bool) :
      mutualInfo ((W.joint q).map (fun z => ((z.1, z.2.2.2.2), z.2.2.2.1))) =
      mutualInfo ((W.joint (q.map Bool.not)).map (fun z => ((z.1, z.2.2.2.1), z.2.2.2.2))) := by
    rw [hflip, Bridge.map_comp_eq]
    have h := mutualInfo_map_equiv ((W.joint q).map (fun z => ((z.1, z.2.2.2.2), z.2.2.2.1)))
      (genieBoolNot.prodCongr flip.symm) flip
    rw [Bridge.map_comp_eq] at h
    exact h.symm
  unfold Problems.BinarySkewSymmetricBc.bsscSumCapacity
  refine csSup_le ⟨_, _, Known.Certificates.BroadcastChannel.martonInnerBound_subset_bcCapacityRegion' _
    BsscRtdMartonPoint.rtd_mem_martonInnerBound, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact gn_thm8_outer_bound binarySkewSymmetricBC W hGN hY hJ hlin hlam0 hlam1 p hp

/-- The particular genie witness used by the rational interval certificate. -/
theorem bsscSumCapacity_le_gnThm8Value
    (hGN : GohariNair22Thm8 binarySkewSymmetricBC gnBsscGenie) :
    Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤ gnThm8Value gnBsscGenie (213 / 256) := by
  exact bsscSumCapacity_le_skew_genie gnBsscGenie genieBoolNot
    (fun x y z j jhat => gnBsscGenie_skew x y z j jhat) hGN (by norm_num) (by norm_num)

/-- The printed degradation of the first genie from the first BSSC output. -/
theorem gnBsscGenie_degraded (x y j : Bool) :
    (∑ z : Bool, ∑ jhat : Bool, gnBsscGenie.trans x (y, z, j, jhat)) =
      (marginalFst binarySkewSymmetricBC).trans x y * gnBsscGenieRow y j := by
  cases x <;> cases y <;> cases j <;>
    norm_num [gnBsscGenie, gnBsscGenieRow, binarySkewSymmetricBC, marginalFst, Fintype.sum_bool]

/-- The two concrete genies are conditionally independent given the BSSC input. -/
theorem gnBsscGenie_independent_given_input (x j jhat : Bool) :
    (∑ y : Bool, ∑ z : Bool, gnBsscGenie.trans x (y, z, j, jhat)) =
      (∑ y : Bool, ∑ z : Bool, ∑ h : Bool, gnBsscGenie.trans x (y, z, j, h)) *
      (∑ y : Bool, ∑ z : Bool, ∑ g : Bool, gnBsscGenie.trans x (y, z, g, jhat)) := by
  cases x <;> cases j <;> cases jhat <;>
    norm_num [gnBsscGenie, gnBsscGenieRow, binarySkewSymmetricBC, Fintype.sum_bool]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gn_thm8_outer_bound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscSumCapacity_le_skew_genie,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gnBsscGenie_marginal,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gnBsscGenie_degraded,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.gnBsscGenie_independent_given_input,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscSumCapacity_le_gnThm8Value] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
