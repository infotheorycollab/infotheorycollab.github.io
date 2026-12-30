import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.FiveIntervalMI
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.XorPairAndQuarter
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.SeparateConcavity

/-!
# Theorem 4: Binary XOR Exact Symmetric Capacity and Sharp `α = 1/4` Product-Law Threshold

Proves both parts of Theorem 4 (`thm:xor`):
1. `theorem4_xor_part1`: for every rational `a / b ∈ (0, 1)`,
   `multiLetterRay xorMac a b ha hab 1 1 = 1 / 2`, witnessed directly by the correlated pair code
   from `XorPairAndQuarter.lean` (with `H(U₁, U₂ | Z_e) ≤ 1` bit at every delay `e`).
2. `theorem4_xor_part2`: for every rational `a / b ∈ (0, 1)`,
   `xorProdRay a b ha hab = 1 / 2 ↔ 4 * a ≤ b` (i.e., `a / b ≤ 1 / 4`).
   - Achievability (`a / b ≤ 1 / 4`): explicit guard-band product law analyzed via
     `five_interval_exact_le` and its swapped counterpart `five_interval_exact_ge`.
   - Converse (`a / b > 1 / 4`): discrete triangle-sum `L¹` rigidity via `ψ(p, q)` and `φ(p, q)`
     on the compact square `[0, 1]²`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Swapped Five-Interval Formula (`e₂ ≤ e₁`) -/

/-- Swap users in a MAC channel. -/
def swapMAC {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) : MACChannel X₂ X₁ Y where
  trans x y := W.trans (x.2, x.1) y
  nonneg x y := W.nonneg (x.2, x.1) y
  sum_one x := W.sum_one (x.2, x.1)

/-- Swap subset index `.s1 ↔ .s2`, fixing `.s12`. -/
def swapSubset : SubsetId → SubsetId
  | .s1 => .s2
  | .s2 => .s1
  | .s12 => .s12

/-- `shortJ_S` under swapping users 1 and 2. -/
lemma shortJ_S_swap {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    shortJ_S W hd P₁ P₂ S e₁ e₂ he₁ he₂ =
      shortJ_S (swapMAC W) hd P₂ P₁ (swapSubset S) e₂ e₁ he₂ he₁ := by
  classical
  let J := shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂
  let J' := shortBlockJoint (swapMAC W) hd P₂ P₁ e₂ e₁ he₂ he₁
  let eJ : ((Fin m → X₁) × (Fin m → X₂) × (Fin (m + d_m) → Y)) ≃
      ((Fin m → X₂) × (Fin m → X₁) × (Fin (m + d_m) → Y)) :=
    { toFun := fun t => (t.2.1, t.1, t.2.2)
      invFun := fun t => (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hJmap : J.map eJ = J' := by
    unfold J J' shortBlockJoint shortBlockFullJoint ProbDist.map
    congr; funext ⟨u₂, u₁, z⟩
    dsimp only [eJ, Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single (u₁, u₂, z)]
    · simp only [↓reduceIte]
      let eFull : (((Fin m → X₁) × (Fin m → X₁) × (Fin m → X₁)) ×
            ((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) ≃
          (((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) ×
            ((Fin m → X₁) × (Fin m → X₁) × (Fin m → X₁)) × (Fin (m + d_m) → Y)) :=
        { toFun := fun t => (t.2.1, t.1, t.2.2)
          invFun := fun t => (t.2.1, t.1, t.2.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      refine Fintype.sum_equiv eFull _ _ fun t => ?_
      dsimp only [eFull, Equiv.coe_fn_mk]
      have hcond : ((t.1.2.1, t.2.1.2.1, t.2.2) = (u₁, u₂, z)) ↔ ((t.2.1.2.1, t.1.2.1, t.2.2) = (u₂, u₁, z)) := by
        simp only [Prod.mk.injEq]; tauto
      by_cases hc : (t.1.2.1, t.2.1.2.1, t.2.2) = (u₁, u₂, z)
      · rw [if_pos hc, if_pos (hcond.mp hc)]
        have hpow : (W.power (m + d_m)).trans
            (fun j => (shortShiftedSym hd t.1.1 t.1.2.1 t.1.2.2 e₁ he₁ j,
                       shortShiftedSym hd t.2.1.1 t.2.1.2.1 t.2.1.2.2 e₂ he₂ j)) t.2.2 =
            ((swapMAC W).power (m + d_m)).trans
            (fun j => (shortShiftedSym hd t.2.1.1 t.2.1.2.1 t.2.1.2.2 e₂ he₂ j,
                       shortShiftedSym hd t.1.1 t.1.2.1 t.1.2.2 e₁ he₁ j)) t.2.2 := by
          unfold DMC.power swapMAC; rfl
        rw [hpow]; ring
      · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
    · intro x _ hne; split_ifs with h
      · exfalso; apply hne
        rcases x with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  cases S with
  | s1 =>
    dsimp only [shortJ_S, swapSubset]
    change condMutualInfo (J.map (fun t => (t.1, t.2.2, t.2.1))) =
      condMutualInfo (J'.map (fun t => (t.2.1, t.2.2, t.1)))
    rw [← hJmap, map_comp_eq]; rfl
  | s2 =>
    dsimp only [shortJ_S, swapSubset]
    change condMutualInfo (J.map (fun t => (t.2.1, t.2.2, t.1))) =
      condMutualInfo (J'.map (fun t => (t.1, t.2.2, t.2.1)))
    rw [← hJmap, map_comp_eq]; rfl
  | s12 =>
    dsimp only [shortJ_S, swapSubset]
    change mutualInfo (J.map (fun t => ((t.1, t.2.1), t.2.2))) =
      mutualInfo (J'.map (fun t => ((t.1, t.2.1), t.2.2)))
    let esw : (((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) ≃
        (((Fin m → X₂) × (Fin m → X₁)) × (Fin (m + d_m) → Y)) :=
      { toFun := fun t => ((t.1.2, t.1.1), t.2)
        invFun := fun t => ((t.1.2, t.1.1), t.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hmap2 : (J.map (fun t => ((t.1, t.2.1), t.2.2))).map esw =
        J'.map (fun t => ((t.1, t.2.1), t.2.2)) := by
      rw [← hJmap, map_comp_eq, map_comp_eq]; rfl
    unfold mutualInfo
    have hfst : (J'.map (fun t => ((t.1, t.2.1), t.2.2))).fst =
        ((J.map (fun t => ((t.1, t.2.1), t.2.2))).fst).map Prod.swap := by
      rw [← hmap2, ← probDist_map_fst, ← probDist_map_fst]
      simp_rw [map_comp_eq]; rfl
    have hsnd : (J'.map (fun t => ((t.1, t.2.1), t.2.2))).snd =
        (J.map (fun t => ((t.1, t.2.1), t.2.2))).snd := by
      rw [← hmap2, ← probDist_map_snd, ← probDist_map_snd, map_comp_eq]; rfl
    rw [← hmap2, shannonEntropy_map_equiv esw, hmap2, hfst, hsnd, shannonEntropy_swap]

/-- `macF_S` under swapping users 1 and 2. -/
lemma macF_S_swap {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) (p : ProbDist X₁) (q : ProbDist X₂) :
    macF_S (swapMAC W) (swapSubset S) q p = macF_S W S p q := by
  let e : ((X₁ × X₂) × Y) ≃ ((X₂ × X₁) × Y) :=
    { toFun := fun t => ((t.1.2, t.1.1), t.2)
      invFun := fun t => ((t.1.2, t.1.1), t.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hJ : (W.joint (p.prod q)).map e = (swapMAC W).joint (q.prod p) := by
    classical
    unfold ProbDist.map DMC.joint ProbDist.prod swapMAC
    congr; funext ⟨⟨a₂, a₁⟩, b⟩; dsimp only [e, Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single ((a₁, a₂), b)]
    · simp [mul_comm]
    · intro t _ hne; split_ifs with h
      · exfalso; apply hne; have := congrArg e.symm h; simpa [e] using this
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  cases S with
  | s1 =>
    dsimp only [macF_S, swapSubset]
    rw [← hJ, map_comp_eq]; rfl
  | s2 =>
    dsimp only [macF_S, swapSubset]
    rw [← hJ, map_comp_eq]; rfl
  | s12 =>
    dsimp only [macF_S, swapSubset]
    unfold mutualInfo
    have hfst : ((swapMAC W).joint (q.prod p)).fst = q.prod p := dmc_joint_fst _ _
    have hfst' : (W.joint (p.prod q)).fst = p.prod q := dmc_joint_fst _ _
    have hsnd : ((swapMAC W).joint (q.prod p)).snd = (W.joint (p.prod q)).snd := by
      rw [← hJ, ← probDist_map_snd, map_comp_eq]; exact probDist_map_snd _
    rw [← hJ, shannonEntropy_map_equiv e, hJ, hfst, hfst', hsnd, shannonEntropy_prod, shannonEntropy_prod]
    ring

/-- `macCondDep` is symmetric under swapping users 1 and 2. -/
lemma macCondDep_swap {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) :
    macCondDep (swapMAC W) q p = macCondDep W p q := by
  let e : ((X₁ × X₂) × Y) ≃ ((X₂ × X₁) × Y) :=
    { toFun := fun t => ((t.1.2, t.1.1), t.2)
      invFun := fun t => ((t.1.2, t.1.1), t.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hJ : (W.joint (p.prod q)).map e = (swapMAC W).joint (q.prod p) := by
    classical
    unfold ProbDist.map DMC.joint ProbDist.prod swapMAC
    congr; funext ⟨⟨a₂, a₁⟩, b⟩; dsimp only [e, Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single ((a₁, a₂), b)]
    · simp [mul_comm]
    · intro t _ hne; split_ifs with h
      · exfalso; apply hne; have := congrArg e.symm h; simpa [e] using this
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [macCondDep, condMutualInfo]
  rw [← hJ]
  let esw : (X₁ × X₂ × Y) ≃ (X₂ × X₁ × Y) :=
    { toFun := fun t => (t.2.1, t.1, t.2.2)
      invFun := fun t => (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let Q := (W.joint (p.prod q)).map (fun t => (t.1.1, t.1.2, t.2))
  have h1 : ((W.joint (p.prod q)).map e).map (fun t : (X₂ × X₁) × Y => (t.1.1, t.1.2, t.2)) =
      Q.map esw := by
    rw [map_comp_eq, map_comp_eq]; rfl
  have hes : shannonEntropy (Q.map esw) = shannonEntropy Q :=
    shannonEntropy_map_equiv esw _
  have ha : (Q.map esw).map (fun t : X₂ × X₁ × Y => (t.1, t.2.2)) = Q.map (fun t => (t.2.1, t.2.2)) := by
    rw [map_comp_eq]; rfl
  have hb : (Q.map esw).map (fun t : X₂ × X₁ × Y => (t.2.1, t.2.2)) = Q.map (fun t => (t.1, t.2.2)) := by
    rw [map_comp_eq]; rfl
  have hc : (Q.map esw).map (fun t : X₂ × X₁ × Y => t.2.2) = Q.map (fun t => t.2.2) := by
    rw [map_comp_eq]; rfl
  rw [h1, hes, ha, hb, hc]; ring

/-- Five-interval exact formula for `e₂ ≤ e₁`, obtained by swapping users in `five_interval_exact_le`. -/
theorem five_interval_exact_ge {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂)
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) (hle : e₂ ≤ e₁) :
    let s := e₁ - e₂
    shortJ_S W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂ =
      (∑ k : Fin m, macF_S W S (p ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) (q k)) -
      (∑ k : Fin s, macCondDep W (p ⟨m - s + k.val, by omega⟩) (q ⟨k.val, by omega⟩)) := by
  intro s
  rw [shortJ_S_swap W hd (prodBlockDist p) (prodBlockDist q) S e₁ e₂ he₁ he₂,
      five_interval_exact_le (swapMAC W) hd q p (swapSubset S) e₂ e₁ he₂ he₁ hle]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => macF_S_swap W S _ _
  · refine Finset.sum_congr rfl fun k _ => macCondDep_swap W _ _

/-! ### Exact Single-Letter Formulas for `xorMac` -/

lemma xorMac_joint_eq_map (p q : ProbDist Bool) :
    xorMac.joint (p.prod q) = (p.prod q).map (fun x => (x, xor x.1 x.2)) := by
  classical
  unfold DMC.joint ProbDist.map xorMac
  congr; funext ⟨⟨a, b⟩, y⟩
  dsimp only
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases hy : y = xor a b
      · subst hy; simp
      · have hy' : xor a b ≠ y := Ne.symm hy
        simp [hy, hy']
    · intro b' _ hb; split_ifs with h
      · exact absurd (congrArg (fun t => t.1.2) h) hb
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha; refine Finset.sum_eq_zero fun b' _ => by
      split_ifs with h
      · exact absurd (congrArg (fun t => t.1.1) h) ha
      · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shannonEntropy_bool_eq_binaryEntropy (p : ProbDist Bool) :
    shannonEntropy p = binaryEntropy (p.pmf true) := by
  have hsum : p.pmf false + p.pmf true = 1 := by
    have := p.sum_one; rw [Fintype.sum_bool] at this; linarith
  have hf : p.pmf false = 1 - p.pmf true := by linarith
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool, hf]

lemma xorMac_out_pmf_true (p q : ProbDist Bool) :
    (xorMac.joint (p.prod q)).snd.pmf true =
      p.pmf true + q.pmf true - 2 * p.pmf true * q.pmf true := by
  have hp : p.pmf false = 1 - p.pmf true := by
    have := p.sum_one; rw [Fintype.sum_bool] at this; linarith
  have hq : q.pmf false = 1 - q.pmf true := by
    have := q.sum_one; rw [Fintype.sum_bool] at this; linarith
  unfold ProbDist.snd DMC.joint ProbDist.prod xorMac
  dsimp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hp, hq]
  simp; ring

lemma xorMac_joint_entropies (p q : ProbDist Bool) :
    let J := xorMac.joint (p.prod q)
    shannonEntropy J = shannonEntropy p + shannonEntropy q ∧
    shannonEntropy (J.map (fun t => (t.1.1, t.2))) = shannonEntropy p + shannonEntropy q ∧
    shannonEntropy (J.map (fun t => (t.1.2, t.2))) = shannonEntropy p + shannonEntropy q ∧
    shannonEntropy J.snd = binaryEntropy (p.pmf true + q.pmf true - 2 * p.pmf true * q.pmf true) := by
  intro J
  have hJ : J = (p.prod q).map (fun x => (x, xor x.1 x.2)) := xorMac_joint_eq_map p q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ, shannonEntropy_map_injective (p.prod q) (fun x₁ x₂ h => congrArg Prod.fst h), shannonEntropy_prod]
  · rw [hJ, map_comp_eq, shannonEntropy_map_injective (p.prod q), shannonEntropy_prod]
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 : a₁ = a₂ := congrArg Prod.fst h
    have h2 : xor a₁ b₁ = xor a₂ b₂ := congrArg Prod.snd h
    subst h1
    have h3 : b₁ = b₂ := by cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all
    subst h3; rfl
  · rw [hJ, map_comp_eq, shannonEntropy_map_injective (p.prod q), shannonEntropy_prod]
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h2 : b₁ = b₂ := congrArg Prod.fst h
    have h1 : xor a₁ b₁ = xor a₂ b₂ := congrArg Prod.snd h
    subst h2
    have h3 : a₁ = a₂ := by cases b₁ <;> cases a₁ <;> cases a₂ <;> simp_all
    subst h3; rfl
  · rw [shannonEntropy_bool_eq_binaryEntropy, xorMac_out_pmf_true]

lemma xorMac_formulas (p q : ProbDist Bool) :
    macF_S xorMac .s1 p q = shannonEntropy p ∧
    macF_S xorMac .s2 p q = shannonEntropy q ∧
    macF_S xorMac .s12 p q = binaryEntropy (p.pmf true + q.pmf true - 2 * p.pmf true * q.pmf true) ∧
    macCondDep xorMac p q = shannonEntropy p + shannonEntropy q -
      binaryEntropy (p.pmf true + q.pmf true - 2 * p.pmf true * q.pmf true) := by
  obtain ⟨hJ, h1Y, h2Y, hY⟩ := xorMac_joint_entropies p q
  let J := xorMac.joint (p.prod q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [macF_S, condMutualInfo]
    let e : ((Bool × Bool) × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun t => (t.1.1, t.2, t.1.2), invFun := fun t => ((t.1, t.2.2), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have hm1 : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) = p.prod q := by
      rw [map_comp_eq]; exact (probDist_map_fst J).trans (dmc_joint_fst _ _)
    have hm2 : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)) =
        (J.map (fun t => (t.1.2, t.2))).map Prod.swap := by
      rw [map_comp_eq, map_comp_eq]; rfl
    have hJe : shannonEntropy (J.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy J :=
      shannonEntropy_map_equiv e J
    have hm3 : (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = q := by
      have : ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))).snd = q := by
        rw [hm1, probDist_prod_snd]
      rw [← this, ← probDist_map_snd, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
    rw [hJe, hm1, hm2, hm3, shannonEntropy_swap, shannonEntropy_prod, hJ, h2Y]
    ring
  · dsimp only [macF_S, condMutualInfo]
    let e : ((Bool × Bool) × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun t => (t.1.2, t.2, t.1.1), invFun := fun t => ((t.2.2, t.1), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have hJe : shannonEntropy (J.map (fun t => (t.1.2, t.2, t.1.1))) = shannonEntropy J :=
      shannonEntropy_map_equiv e J
    have hm1 : (J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2)) = (p.prod q).map Prod.swap := by
      rw [map_comp_eq]; change J.map (Prod.swap ∘ Prod.fst) = _
      rw [← map_comp_eq, probDist_map_fst, dmc_joint_fst]
    have hm2 : (J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2)) =
        (J.map (fun t => (t.1.1, t.2))).map Prod.swap := by
      rw [map_comp_eq, map_comp_eq]; rfl
    have hm3 : (J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => t.2.2) = p := by
      have : ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2))).snd = p := by
        rw [hm1, snd_map_swap, probDist_prod_fst]
      rw [← this, ← probDist_map_snd, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
    rw [hJe, hm1, hm2, hm3, shannonEntropy_swap, shannonEntropy_swap,
      shannonEntropy_prod, hJ, h1Y]
    ring
  · dsimp only [macF_S, mutualInfo]
    rw [dmc_joint_fst, shannonEntropy_prod, hJ, hY]; ring
  · dsimp only [macCondDep, condMutualInfo]
    let e : ((Bool × Bool) × Bool) ≃ (Bool × Bool × Bool) :=
      { toFun := fun t => (t.1.1, t.1.2, t.2), invFun := fun t => ((t.1, t.2.1), t.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
    have hJe : shannonEntropy (J.map (fun t => (t.1.1, t.1.2, t.2))) = shannonEntropy J :=
      shannonEntropy_map_equiv e J
    have hm1 : (J.map (fun t => (t.1.1, t.1.2, t.2))).map (fun t => (t.1, t.2.2)) =
        J.map (fun t => (t.1.1, t.2)) := by rw [map_comp_eq]; rfl
    have hm2 : (J.map (fun t => (t.1.1, t.1.2, t.2))).map (fun t => (t.2.1, t.2.2)) =
        J.map (fun t => (t.1.2, t.2)) := by rw [map_comp_eq]; rfl
    have hm3 : (J.map (fun t => (t.1.1, t.1.2, t.2))).map (fun t => t.2.2) = J.snd := by
      rw [map_comp_eq, ← probDist_map_snd]; rfl
    rw [hJe, hm1, hm2, hm3, hJ, h1Y, h2Y, hY]; ring

/-! ### Theorem 4(1): `multiLetterRay xorMac a b ha hab 1 1 = 1 / 2` -/

/-- Upper bound `shortMinJ_S xorMac hd P₁ P₂ .s12 ≤ m` (since `|Y| = 2`, at zero delay
    `Z_{(0,0)}` only depends on the `m` overlapping coordinates? Even simpler:
    `J_{s12}(0, 0) ≤ H(U₁, U₂) - H(U₁, U₂ | Z)` — wait, `Z` has length `m + d`, NOT `m`!
    Instead, `shortJ_S xorMac hd P₁ P₂ .s12 0 0 ≤ m` because at `e₁ = e₂ = 0`, the last `d`
    coordinates of `Z` depend ONLY on `(U₁⁺, U₂⁺)`, which are independent of `(U₁, U₂)`!). -/
lemma shortJ_S_s12_zero_le_card {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) :
    shortJ_S W hd P₁ P₂ .s12 0 0 (Nat.zero_le _) (Nat.zero_le _) ≤
      (m : ℝ) * log2 (Fintype.card Y : ℝ) := by
  -- At `e₁ = e₂ = 0`, `Z = (Z_curr, Z_next)` where `Z_curr : Fin m → Y` and `Z_next : Fin d_m → Y`
  -- is independent of `(U₁, U₂, Z_curr)`!
  -- Actually, even simpler: `shortJ_S ... .s12 0 0 = I(U₁, U₂; Z_curr, Z_next) = I(U₁, U₂; Z_curr)`
  -- ≤ `H(Z_curr) ≤ m * log2 |Y|`!
  classical
  let J := shortBlockJoint W hd P₁ P₂ 0 0 (Nat.zero_le _) (Nat.zero_le _)
  -- Split `z : Fin (m + d_m) → Y` into `(zL : Fin m → Y, zR : Fin d_m → Y)`
  let splitZ : (Fin (m + d_m) → Y) ≃ (Fin m → Y) × (Fin d_m → Y) :=
    { toFun := fun z => (fun j => z ⟨j.val, by omega⟩, fun j => z ⟨m + j.val, by omega⟩)
      invFun := fun p j => if h : j.val < m then p.1 ⟨j.val, h⟩ else p.2 ⟨j.val - m, by omega⟩
      left_inv := fun z => by
        funext j; dsimp only
        split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨zL, zR⟩ => by
        ext j
        · simp [j.isLt]
        · have : ¬ m + j.val < m := by omega
          simp [this] }
  -- Under `shortBlockEffDMC W hd P₁ P₂ 0 0`, `(U₁, U₂, Z_curr)` and `Z_next` are independent!
  let A : ProbDist (((Fin m → X₁) × (Fin m → X₂)) × (Fin m → Y)) :=
    (dmcPre (W.power m) (fun u j => (u.1 j, u.2 j))).joint (P₁.prod P₂)
  -- Actually, we can compute `B` directly as the marginal of `((u₁⁺, u₂⁺), z_next)`!
  let Bfull : ProbDist (Fin d_m → Y) :=
    { pmf := fun zR =>
        ∑ u₁n : Fin m → X₁, ∑ u₂n : Fin m → X₂,
          P₁.pmf u₁n * P₂.pmf u₂n *
            (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) zR
      nonneg := fun zR => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) ((W.power d_m).nonneg _ _)
      sum_one := by
        rw [Finset.sum_comm]
        calc ∑ u₁n : Fin m → X₁, ∑ zR : Fin d_m → Y, ∑ u₂n : Fin m → X₂,
              P₁.pmf u₁n * P₂.pmf u₂n *
                (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) zR
            = ∑ u₁n : Fin m → X₁, ∑ u₂n : Fin m → X₂, ∑ zR : Fin d_m → Y,
              P₁.pmf u₁n * P₂.pmf u₂n *
                (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) zR :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u₁n : Fin m → X₁, ∑ u₂n : Fin m → X₂, P₁.pmf u₁n * P₂.pmf u₂n := by
                refine Finset.sum_congr rfl fun u₁n _ => Finset.sum_congr rfl fun u₂n _ => ?_
                rw [← Finset.mul_sum, (W.power d_m).sum_one, mul_one]
          _ = 1 := by simp_rw [← Finset.mul_sum, P₂.sum_one, mul_one]; exact P₁.sum_one }
  let eAll : (((Fin m → X₁) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) ≃
      ((((Fin m → X₁) × (Fin m → X₂)) × (Fin m → Y)) × (Fin d_m → Y)) :=
    { toFun := fun t => ((t.1, (splitZ t.2).1), (splitZ t.2).2)
      invFun := fun t => (t.1.1, splitZ.symm (t.1.2, t.2))
      left_inv := fun ⟨u, z⟩ => by simp
      right_inv := fun ⟨⟨u, zL⟩, zR⟩ => by simp }
  have hprod : (J.map (fun t => ((t.1, t.2.1), t.2.2))).map eAll = A.prod Bfull := by
    rw [shortBlockJoint_eq_effDMC W hd P₁ P₂ 0 0 (Nat.zero_le _) (Nat.zero_le _)]
    unfold A Bfull ProbDist.map ProbDist.prod DMC.joint dmcPre shortBlockEffDMC
    congr; funext ⟨⟨⟨u₁, u₂⟩, zL⟩, zR⟩
    dsimp only [eAll, Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single ((u₁, u₂), splitZ.symm (zL, zR))]
    · rw [if_pos (by simp)]
      have hpow : ∀ (u₁p u₁n : Fin m → X₁) (u₂p u₂n : Fin m → X₂),
          (W.power (m + d_m)).trans
            (fun j => (shortShiftedSym hd u₁p u₁ u₁n 0 (Nat.zero_le _) j,
                       shortShiftedSym hd u₂p u₂ u₂n 0 (Nat.zero_le _) j))
            (splitZ.symm (zL, zR)) =
          (W.power m).trans (fun j => (u₁ j, u₂ j)) zL *
          (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) zR := by
        intro u₁p u₁n u₂p u₂n
        unfold DMC.power; dsimp only
        rw [Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : ¬ (Fin.castAdd d_m j).val < 0 := by omega
          have h2 : (Fin.castAdd d_m j).val < 0 + m := by simp [j.isLt]
          have h3 : (Fin.castAdd d_m j).val < m := by simp [j.isLt]
          simp [shortShiftedSym, splitZ, h1, h2, h3]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : ¬ (Fin.natAdd m j).val < 0 := by omega
          have h2 : ¬ (Fin.natAdd m j).val < 0 + m := by simp
          have h3 : ¬ (Fin.natAdd m j).val < m := by simp
          have h4 : (Fin.natAdd m j).val - m = j.val := by simp
          simp [shortShiftedSym, splitZ, h1, h2, h3, h4]
      -- Now factor the sum over `u₁p, u₁n, u₂p, u₂n`!
      simp_rw [hpow]
      have hpull : ∀ u₁p u₁n u₂p u₂n,
          P₁.pmf u₁p * P₁.pmf u₁n * P₂.pmf u₂p * P₂.pmf u₂n *
            ((W.power m).trans (fun j => (u₁ j, u₂ j)) zL *
              (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) zR) =
          (P₁.pmf u₁p * P₂.pmf u₂p) * ((W.power m).trans (fun j => (u₁ j, u₂ j)) zL *
            (P₁.pmf u₁n * P₂.pmf u₂n *
              (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) zR)) := by
        intros; ring
      simp_rw [hpull]
      have hsum_p : ∑ u₁p : Fin m → X₁, ∑ u₂p : Fin m → X₂, P₁.pmf u₁p * P₂.pmf u₂p = 1 := by
        simp_rw [← Finset.mul_sum, P₂.sum_one, mul_one]; exact P₁.sum_one
      -- Factor out the `(u₁p, u₂p)` sums
      trans P₁.pmf u₁ * P₂.pmf u₂ *
        ((∑ u₁p : Fin m → X₁, ∑ u₂p : Fin m → X₂, P₁.pmf u₁p * P₂.pmf u₂p) *
          ((W.power m).trans (fun j => (u₁ j, u₂ j)) zL *
            ∑ u₁n : Fin m → X₁, ∑ u₂n : Fin m → X₂,
              P₁.pmf u₁n * P₂.pmf u₂n *
                (W.power d_m).trans (fun j => (u₁n ⟨j.val, by omega⟩, u₂n ⟨j.val, by omega⟩)) zR))
      · congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₁p _ => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₂p _ => ?_
        rw [Finset.mul_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁n _ => ?_
        rw [Finset.mul_sum]
        rw [Finset.mul_sum]
      · rw [hsum_p, one_mul]; ring
    · intro t _ hne; split_ifs with h
      · exfalso; apply hne
        have := congrArg eAll.symm h; simpa [eAll] using this
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Therefore `I(U₁, U₂; Z) = I(U₁, U₂; Z_curr) ≤ H(Z_curr) ≤ m * log2 |Y|`!
  have hmi_eq : shortJ_S W hd P₁ P₂ .s12 0 0 (Nat.zero_le _) (Nat.zero_le _) = mutualInfo A := by
    dsimp only [shortJ_S, mutualInfo]
    have hH_all : shannonEntropy (J.map (fun t => ((t.1, t.2.1), t.2.2))) =
        shannonEntropy A + shannonEntropy Bfull := by
      rw [← shannonEntropy_map_equiv eAll, hprod, shannonEntropy_prod]
    have hfst : (J.map (fun t => ((t.1, t.2.1), t.2.2))).fst = A.fst := by
      rw [shortBlockJoint_eq_effDMC, dmc_joint_fst]; exact (dmc_joint_fst _ _).symm
    have hsnd : (J.map (fun t => ((t.1, t.2.1), t.2.2))).snd.map splitZ = A.snd.prod Bfull := by
      have h1 : ((J.map (fun t => ((t.1, t.2.1), t.2.2))).map eAll).map (fun t => (t.1.2, t.2)) =
          (J.map (fun t => ((t.1, t.2.1), t.2.2))).snd.map splitZ := by
        rw [← probDist_map_snd]; simp_rw [map_comp_eq]; rfl
      rw [← h1, hprod]
      have hid : Bfull.map id = Bfull := by
        have : ∀ (P : ProbDist (Fin d_m → Y)), P.map id = P := by
          intro ⟨pmf, hnn, hsum⟩
          dsimp only [ProbDist.map]
          congr 1; funext x; dsimp only [id_eq]
          refine (Finset.sum_eq_single x ?_ ?_).trans (by simp)
          · intro y _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact this Bfull
      have hp := probDist_prod_map_prod A Bfull Prod.snd id
      rw [probDist_map_snd, hid] at hp
      exact hp
    have hH_snd : shannonEntropy (J.map (fun t => ((t.1, t.2.1), t.2.2))).snd =
        shannonEntropy A.snd + shannonEntropy Bfull := by
      rw [← shannonEntropy_map_equiv splitZ, hsnd, shannonEntropy_prod]
    rw [hH_all, hfst, hH_snd]; ring
  rw [hmi_eq]
  have hle : mutualInfo A ≤ shannonEntropy A.snd := by
    unfold mutualInfo
    have h1 : shannonEntropy A.fst ≤ shannonEntropy A := by
      rw [← probDist_map_fst]; exact shannonEntropy_map_le _ _
    linarith
  haveI : Nonempty (Fin m → Y) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := A.snd.sum_one
    rw [Fintype.sum_empty] at this
    linarith
  have hcard : shannonEntropy A.snd ≤ log2 (Fintype.card (Fin m → Y) : ℝ) :=
    shannonEntropy_le_log2_card A.snd
  have hlog : log2 (Fintype.card (Fin m → Y) : ℝ) = (m : ℝ) * log2 (Fintype.card Y : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    unfold log2
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
  linarith

private lemma shortMinJ_S_le_zero {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) (S : SubsetId) :
    shortMinJ_S W hd P₁ P₂ S ≤ shortJ_S W hd P₁ P₂ S 0 0 (Nat.zero_le _) (Nat.zero_le _) := by
  let f : Fin (d_m + 1) × Fin (d_m + 1) → ℝ := fun e =>
    shortJ_S W hd P₁ P₂ S e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)
  change Finset.univ.inf' Finset.univ_nonempty f ≤ f (⟨0, Nat.succ_pos d_m⟩, ⟨0, Nat.succ_pos d_m⟩)
  exact Finset.inf'_le f (Finset.mem_univ _)

set_option maxHeartbeats 400000 in
/-- Theorem 4(1): For the noiseless binary XOR MAC `W_⊕` and every rational `α = a / b ∈ (0, 1)`,
    `multiLetterRay xorMac a b ha hab 1 1 = 1 / 2`. -/
theorem theorem4_xor_part1 (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    multiLetterRay xorMac a b ha hab 1 1 = 1 / 2 := by
  let Sset := { R : ℝ | ∃ (k : ℕ) (hk : 1 ≤ k)
    (P₁ : ProbDist (Fin (k * b) → Bool)) (P₂ : ProbDist (Fin (k * b) → Bool)),
    have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      (1 / ((k * b : ℕ) * weightSum S 1 1)) * shortMinJ_S xorMac hd P₁ P₂ S) }
  have hne : Sset.Nonempty := by
    refine ⟨_, 1, le_rfl, ProbDist.uniform, ProbDist.uniform, rfl⟩
  have hle : ∀ R ∈ Sset, R ≤ 1 / 2 := by
    rintro R ⟨k, hk, P₁, P₂, rfl⟩
    have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / ((k * b : ℕ) * weightSum S 1 1)) * shortMinJ_S xorMac hd P₁ P₂ S) ≤
        (1 / ((k * b : ℕ) * weightSum .s12 1 1)) * shortMinJ_S xorMac hd P₁ P₂ .s12 :=
      Finset.inf'_le (f := fun S : SubsetId =>
        (1 / ((k * b : ℕ) * weightSum S 1 1)) * shortMinJ_S xorMac hd P₁ P₂ S) (Finset.mem_univ SubsetId.s12)
    have hmin_le : shortMinJ_S xorMac hd P₁ P₂ .s12 ≤
        shortJ_S xorMac hd P₁ P₂ .s12 0 0 (Nat.zero_le _) (Nat.zero_le _) :=
      shortMinJ_S_le_zero xorMac hd P₁ P₂ .s12
    have h0 := shortJ_S_s12_zero_le_card xorMac hd P₁ P₂
    have hlog2 : log2 (Fintype.card Bool : ℝ) = 1 := by
      unfold log2; rw [Fintype.card_bool, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hlog2, mul_one] at h0
    have hkb_pos : (0 : ℝ) < (k * b : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hw12 : weightSum .s12 1 1 = 2 := by norm_num [weightSum, rateSum]
    rw [hw12] at hinf
    have hbound : (1 / (((k * b : ℕ) : ℝ) * 2)) * shortMinJ_S xorMac hd P₁ P₂ .s12 ≤ 1 / 2 := by
      have : shortMinJ_S xorMac hd P₁ P₂ .s12 ≤ ((k * b : ℕ) : ℝ) := le_trans hmin_le h0
      calc (1 / (((k * b : ℕ) : ℝ) * 2)) * shortMinJ_S xorMac hd P₁ P₂ .s12
          ≤ (1 / (((k * b : ℕ) : ℝ) * 2)) * ((k * b : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / 2 := by field_simp [hkb_pos.ne']
    exact le_trans hinf hbound
  apply le_antisymm (csSup_le hne hle)
  -- Lower bound: for every `r ≥ 1`, take `k = 2 * r`, so `m = 2 * (r * b)` and `d = 2 * r * a`,
  -- and apply `xorPair_shortJ_bounds` with `h = r * b`!
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (2 * ε))
  have hr1 : 1 ≤ r + 1 := by omega
  let k := 2 * (r + 1)
  have hk : 1 ≤ k := by omega
  let h := (r + 1) * b
  have hh : 0 < h := Nat.mul_pos (by omega) (by omega)
  have hkb : k * b = 2 * h := by dsimp [k, h]; ring
  have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have hd' : k * a < 2 * h := by omega
  let P₁ := (ProbDist.uniform (α := Fin h → Bool)).map (xorPairEnc1 (h := h))
  let P₂ := (ProbDist.uniform (α := Fin h → Bool)).map (xorPairEnc2 (h := h))
  let eFin : (Fin (k * b) → Bool) ≃ (Fin (2 * h) → Bool) :=
    Equiv.arrowCongr (finCongr hkb) (Equiv.refl Bool)
  -- Actually easier: just cast `hkb` via `subst` or define directly on `Fin (2 * h)`!
  -- Since `k * b = 2 * h`, `rw [hkb]` works on `m` inside `∃`? Even simpler:
  have hmem : ∀ R, (∃ (P₁' : ProbDist (Fin (2 * h) → Bool)) (P₂' : ProbDist (Fin (2 * h) → Bool)),
      R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / ((2 * h : ℕ) * weightSum S 1 1)) * shortMinJ_S xorMac hd' P₁' P₂' S)) → R ∈ Sset := by
    intro R ⟨P₁', P₂', hR⟩
    refine ⟨k, hk, ?_⟩
    have : ∀ (m : ℕ) (hm : m = 2 * h) (hd_m : k * a < m),
        ∃ (P₁'' : ProbDist (Fin m → Bool)) (P₂'' : ProbDist (Fin m → Bool)),
          R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
            (1 / ((m : ℕ) * weightSum S 1 1)) * shortMinJ_S xorMac hd_m P₁'' P₂'' S) := by
      rintro m rfl hd_m; exact ⟨P₁', P₂', hR⟩
    exact this (k * b) hkb hd
  let Rr := Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
    (1 / ((2 * h : ℕ) * weightSum S 1 1)) * shortMinJ_S xorMac hd' P₁ P₂ S)
  have hRr_mem : Rr ∈ Sset := hmem Rr ⟨P₁, P₂, rfl⟩
  have hRr_ge : 1 / 2 - 1 / (2 * (h : ℝ)) ≤ Rr := by
    apply Finset.le_inf'
    intro S _
    have hmin_ge : ∀ B : ℝ, (∀ e₁ e₂ (he₁ : e₁ ≤ k * a) (he₂ : e₂ ≤ k * a),
        B ≤ shortJ_S xorMac hd' P₁ P₂ S e₁ e₂ he₁ he₂) → B ≤ shortMinJ_S xorMac hd' P₁ P₂ S := by
      intro B hB
      apply Finset.le_inf'
      intro e _
      exact hB e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    cases S with
    | s1 =>
      have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
      rw [hw, mul_one]
      have hJ : (h : ℝ) ≤ shortMinJ_S xorMac hd' P₁ P₂ .s1 :=
        hmin_ge _ fun e₁ e₂ he₁ he₂ => (xorPair_shortJ_bounds hh hd' e₁ e₂ he₁ he₂).1.ge
      calc 1 / 2 - 1 / (2 * (h : ℝ))
          ≤ 1 / 2 := by have : 0 < 1 / (2 * (h : ℝ)) := (by positivity); linarith
        _ = (1 / ((2 * h : ℕ) : ℝ)) * (h : ℝ) := by push_cast; field_simp [hh_pos.ne']
        _ ≤ (1 / ((2 * h : ℕ) : ℝ)) * shortMinJ_S xorMac hd' P₁ P₂ .s1 :=
            mul_le_mul_of_nonneg_left hJ (by positivity)
    | s2 =>
      have hw : weightSum .s2 1 1 = 1 := by norm_num [weightSum, rateSum]
      rw [hw, mul_one]
      have hJ : (h : ℝ) - 1 ≤ shortMinJ_S xorMac hd' P₁ P₂ .s2 :=
        hmin_ge _ fun e₁ e₂ he₁ he₂ => (xorPair_shortJ_bounds hh hd' e₁ e₂ he₁ he₂).2.1
      calc 1 / 2 - 1 / (2 * (h : ℝ))
          = (1 / ((2 * h : ℕ) : ℝ)) * ((h : ℝ) - 1) := by push_cast; field_simp [hh_pos.ne']
        _ ≤ (1 / ((2 * h : ℕ) : ℝ)) * shortMinJ_S xorMac hd' P₁ P₂ .s2 :=
            mul_le_mul_of_nonneg_left hJ (by positivity)
    | s12 =>
      have hw : weightSum .s12 1 1 = 2 := by norm_num [weightSum, rateSum]
      rw [hw]
      have hJ : 2 * (h : ℝ) - 1 ≤ shortMinJ_S xorMac hd' P₁ P₂ .s12 :=
        hmin_ge _ fun e₁ e₂ he₁ he₂ => (xorPair_shortJ_bounds hh hd' e₁ e₂ he₁ he₂).2.2
      calc 1 / 2 - 1 / (2 * (h : ℝ))
          ≤ 1 / 2 - 1 / (4 * (h : ℝ)) := by
            have : 1 / (4 * (h : ℝ)) ≤ 1 / (2 * (h : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            linarith
        _ = (1 / (((2 * h : ℕ) : ℝ) * 2)) * (2 * (h : ℝ) - 1) := by
            push_cast; field_simp [hh_pos.ne']; ring
        _ ≤ (1 / (((2 * h : ℕ) : ℝ) * 2)) * shortMinJ_S xorMac hd' P₁ P₂ .s12 :=
            mul_le_mul_of_nonneg_left hJ (by positivity)
  have hRr_le : Rr ≤ sSup Sset :=
    le_csSup ⟨1 / 2, hle⟩ hRr_mem
  have h1h_le : 1 / (2 * (h : ℝ)) ≤ ε := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hh_ge : 1 / (2 * ε) < (h : ℝ) := by
      have : (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self r
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ ((r + 1) * b : ℕ) := by
        rw [Nat.cast_mul]; exact le_mul_of_one_le_right (by positivity) hb1
      exact lt_of_lt_of_le (lt_trans hr this) h2
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hh_ge
    linarith
  linarith

/-! ### Theorem 4(2), Direction `α ≤ 1/4`: Guard-Band Product Law -/

set_option maxHeartbeats 400000 in
lemma xorProdRay_le_half (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    xorProdRay a b ha hab ≤ 1 / 2 := by
  apply csSup_le
  · refine ⟨_, 1, le_rfl, fun _ => ProbDist.uniform, fun _ => ProbDist.uniform, rfl⟩
  · rintro R ⟨k, hk, p₁, p₂, rfl⟩
    have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / ((k * b : ℕ) * (subsetCard S : ℝ))) *
          shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S) ≤
        (1 / ((k * b : ℕ) * (subsetCard .s12 : ℝ))) *
          shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) .s12 :=
      Finset.inf'_le (f := fun S : SubsetId =>
        (1 / ((k * b : ℕ) * (subsetCard S : ℝ))) *
          shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S) (Finset.mem_univ SubsetId.s12)
    have hmin_le : shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) .s12 ≤
        shortJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) .s12 0 0 (Nat.zero_le _) (Nat.zero_le _) :=
      shortMinJ_S_le_zero xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) .s12
    have h0 := shortJ_S_s12_zero_le_card xorMac hd (prodBlockDist p₁) (prodBlockDist p₂)
    have hlog2 : log2 (Fintype.card Bool : ℝ) = 1 := by
      unfold log2; rw [Fintype.card_bool, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hlog2, mul_one] at h0
    have hkb_pos : (0 : ℝ) < (k * b : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hsc : (subsetCard .s12 : ℝ) = 2 := by norm_num [subsetCard]
    rw [hsc] at hinf
    have hbound : (1 / (((k * b : ℕ) : ℝ) * 2)) *
        shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) .s12 ≤ 1 / 2 := by
      have : shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) .s12 ≤ ((k * b : ℕ) : ℝ) :=
        le_trans hmin_le h0
      calc (1 / (((k * b : ℕ) : ℝ) * 2)) *
            shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) .s12
          ≤ (1 / (((k * b : ℕ) : ℝ) * 2)) * ((k * b : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / 2 := by field_simp [hkb_pos.ne']
    exact le_trans hinf hbound

set_option maxHeartbeats 400000 in
/-- For `4 * a ≤ b` (i.e., `a / b ≤ 1 / 4`), the guard-band product law at `m = b` achieves `1 / 2`. -/
theorem xorProdRay_eq_half_of_le_quarter (a b : ℕ) (ha : 0 < a) (hab : a < b) (hle : 4 * a ≤ b) :
    xorProdRay a b ha hab = 1 / 2 := by
  apply le_antisymm (xorProdRay_le_half a b ha hab)
  let p_det : ProbDist Bool :=
    { pmf := fun b => if b then 0 else 1
      nonneg := fun b => by cases b <;> norm_num
      sum_one := by simp [Fintype.sum_bool] }
  let p_unif : ProbDist Bool := ProbDist.uniform
  have hH_det : shannonEntropy p_det = 0 := by
    unfold shannonEntropy p_det
    simp [Fintype.sum_bool, negPLogP, log2]
  have hH_unif : shannonEntropy p_unif = 1 := by
    rw [(shannonEntropy_eq_log2_card_iff p_unif).mpr rfl]
    unfold log2; rw [Fintype.card_bool, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hpmf_unif : p_unif.pmf true = 1 / 2 := by
    simp [p_unif, ProbDist.uniform]
  have hbin_half : binaryEntropy (1 / 2) = 1 := by
    rw [← hpmf_unif, ← shannonEntropy_bool_eq_binaryEntropy, hH_unif]
  have hdet_cond : ∀ q : ProbDist Bool, macCondDep xorMac p_det q = 0 := fun q => by
    have hpmf_det : p_det.pmf true = 0 := by simp [p_det]
    rw [(xorMac_formulas p_det q).2.2.2, hH_det, hpmf_det, shannonEntropy_bool_eq_binaryEntropy]
    ring_nf
  have hunif_z : ∀ p : ProbDist Bool,
      binaryEntropy (p.pmf true + p_unif.pmf true - 2 * p.pmf true * p_unif.pmf true) = 1 := fun p => by
    rw [hpmf_unif]; ring_nf; exact hbin_half
  -- Define guard-band product law at `k = 1` (`m = 1 * b`, `d = 1 * a`):
  let p₁ : Fin (1 * b) → ProbDist Bool := fun j =>
    if j.val < a ∨ b - a ≤ j.val then p_det else p_unif
  let p₂ : Fin (1 * b) → ProbDist Bool := fun _ => p_unif
  have hd : 1 * a < 1 * b := by omega
  have hmem : (Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      (1 / ((1 * b : ℕ) * (subsetCard S : ℝ))) *
        shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S)) ∈
      { R : ℝ | ∃ (k : ℕ) (hk : 1 ≤ k)
        (p₁' p₂' : Fin (k * b) → ProbDist Bool),
        have hd' : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
        R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
          (1 / ((k * b : ℕ) * (subsetCard S : ℝ))) *
            shortMinJ_S xorMac hd' (prodBlockDist p₁') (prodBlockDist p₂') S) } :=
    ⟨1, le_rfl, p₁, p₂, rfl⟩
  have hle_sup := le_csSup ⟨1 / 2, fun R hR => by
    -- Reuse `xorProdRay_le_half` bound? Actually let's prove upper bound directly via `csSup_le`:
    -- Wait: we need `BddAbove` of the set, which is literally proved inside `xorProdRay_le_half`!
    rcases hR with ⟨k, hk, q₁, q₂, rfl⟩
    have hdk : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    have hinf := Finset.inf'_le (f := fun S : SubsetId =>
      (1 / ((k * b : ℕ) * (subsetCard S : ℝ))) *
        shortMinJ_S xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂) S) (Finset.mem_univ .s12)
    have hmin_le : shortMinJ_S xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂) .s12 ≤
        shortJ_S xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂) .s12 0 0 (Nat.zero_le _) (Nat.zero_le _) :=
      shortMinJ_S_le_zero xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂) .s12
    have h0 := shortJ_S_s12_zero_le_card xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂)
    have hlog2 : log2 (Fintype.card Bool : ℝ) = 1 := by
      unfold log2; rw [Fintype.card_bool, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hlog2, mul_one] at h0
    have hkb_pos : (0 : ℝ) < (k * b : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hsc : (subsetCard .s12 : ℝ) = 2 := by norm_num [subsetCard]
    rw [hsc] at hinf
    have hbound : (1 / (((k * b : ℕ) : ℝ) * 2)) *
        shortMinJ_S xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂) .s12 ≤ 1 / 2 := by
      have : shortMinJ_S xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂) .s12 ≤ ((k * b : ℕ) : ℝ) :=
        le_trans hmin_le h0
      calc (1 / (((k * b : ℕ) : ℝ) * 2)) *
            shortMinJ_S xorMac hdk (prodBlockDist q₁) (prodBlockDist q₂) .s12
          ≤ (1 / (((k * b : ℕ) : ℝ) * 2)) * ((k * b : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / 2 := by field_simp [hkb_pos.ne']
    exact le_trans hinf hbound⟩ hmem
  refine le_trans ?_ hle_sup
  -- Show every `S ∈ {.s1, .s2, .s12}` achieves `≥ 1 / 2`!
  apply Finset.le_inf'
  intro S _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  -- For any `e₁, e₂ ≤ 1 * a`, every crossing term has `p₁` deterministic, so `macCondDep = 0`!
  have hJ_eq : ∀ e₁ e₂ (he₁ : e₁ ≤ 1 * a) (he₂ : e₂ ≤ 1 * a),
      shortJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S e₁ e₂ he₁ he₂ =
        ∑ k : Fin (1 * b), macF_S xorMac S (p₁ k) p_unif := by
    intro e₁ e₂ he₁ he₂
    by_cases hle12 : e₁ ≤ e₂
    · rw [five_interval_exact_le xorMac hd p₁ p₂ S e₁ e₂ he₁ he₂ hle12]
      have hcr : ∑ k : Fin (e₂ - e₁), macCondDep xorMac (p₁ ⟨k.val, by omega⟩) p_unif = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk : k.val < a := by omega
        dsimp only [p₁]; rw [if_pos (Or.inl hk)]; exact hdet_cond p_unif
      rw [hcr, sub_zero]
    · push_neg at hle12
      rw [five_interval_exact_ge xorMac hd p₁ p₂ S e₁ e₂ he₁ he₂ (le_of_lt hle12)]
      have hcr : ∑ k : Fin (e₁ - e₂), macCondDep xorMac (p₁ ⟨1 * b - (e₁ - e₂) + k.val, by omega⟩) p_unif = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk : b - a ≤ 1 * b - (e₁ - e₂) + k.val := by omega
        dsimp only [p₁]; rw [if_pos (Or.inr hk)]; exact hdet_cond p_unif
      rw [hcr, sub_zero]
      -- Reindex `(k + 1*b - s) % (1*b)` which is a bijection on `Fin (1 * b)`!
      let s := e₁ - e₂
      let eShift : Fin (1 * b) ≃ Fin (1 * b) :=
        { toFun := fun k => ⟨(k.val + 1 * b - s) % (1 * b), Nat.mod_lt _ (by omega)⟩
          invFun := fun k => ⟨(k.val + s) % (1 * b), Nat.mod_lt _ (by omega)⟩
          left_inv := fun k => by
            apply Fin.ext; dsimp only
            have hk := k.isLt
            by_cases hks : s ≤ k.val
            · have h1 : (k.val + 1 * b - s) % (1 * b) = k.val - s := by
                have : k.val + 1 * b - s = (k.val - s) + 1 * b := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1, Nat.sub_add_cancel hks, Nat.mod_eq_of_lt hk]
            · have h1 : (k.val + 1 * b - s) % (1 * b) = k.val + 1 * b - s :=
                Nat.mod_eq_of_lt (by omega)
              rw [h1]
              have : k.val + 1 * b - s + s = k.val + 1 * b := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          right_inv := fun k => by
            apply Fin.ext; dsimp only
            have hk := k.isLt
            by_cases hks : k.val + s < 1 * b
            · rw [Nat.mod_eq_of_lt hks]
              have : k.val + s + 1 * b - s = k.val + 1 * b := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · have h1 : (k.val + s) % (1 * b) = k.val + s - 1 * b := by
                have hsplit : k.val + s = (k.val + s - 1 * b) + 1 * b := by omega
                conv_lhs => rw [hsplit]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have : k.val + s - 1 * b + 1 * b - s = k.val := by omega
              rw [this, Nat.mod_eq_of_lt hk] }
      exact Fintype.sum_equiv eShift (fun k => macF_S xorMac S (p₁ (eShift k)) p_unif)
        (fun k => macF_S xorMac S (p₁ k) p_unif) (fun _ => rfl)
  have hmin_eq : shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S =
      ∑ k : Fin (1 * b), macF_S xorMac S (p₁ k) p_unif := by
    apply le_antisymm
    · exact le_trans (shortMinJ_S_le_zero xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S)
        (le_of_eq (hJ_eq 0 0 (Nat.zero_le _) (Nat.zero_le _)))
    · apply Finset.le_inf'
      intro e _
      exact le_of_eq (hJ_eq e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)).symm
  rw [hmin_eq]
  cases S with
  | s1 =>
    have hsc : (subsetCard .s1 : ℝ) = 1 := by norm_num [subsetCard]
    rw [hsc, mul_one]
    have hsum : ∑ k : Fin (1 * b), macF_S xorMac .s1 (p₁ k) p_unif = ((b - 2 * a : ℕ) : ℝ) := by
      simp_rw [(xorMac_formulas _ _).1]
      have hterm : ∀ k : Fin (1 * b), shannonEntropy (p₁ k) = if a ≤ k.val ∧ k.val < b - a then 1 else 0 := fun k => by
        dsimp only [p₁]
        by_cases h : k.val < a ∨ b - a ≤ k.val
        · rw [if_pos h, hH_det, if_neg (by omega)]
        · rw [if_neg h, hH_unif, if_pos (by omega)]
      simp_rw [hterm, Finset.sum_boole]
      congr 1
      have hcard : (Finset.univ.filter (fun k : Fin (1 * b) => a ≤ k.val ∧ k.val < b - a)).card = b - 2 * a := by
        let f : Fin (b - 2 * a) → Fin (1 * b) := fun i => ⟨a + i.val, by omega⟩
        have hbij : Finset.univ.filter (fun k : Fin (1 * b) => a ≤ k.val ∧ k.val < b - a) =
            Finset.univ.image f := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨⟨k.val - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
          · rintro ⟨i, rfl⟩; dsimp [f]; omega
        rw [hbij, Finset.card_image_of_injective _ (fun i j h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [f] at this; omega)), Finset.card_fin]
      exact hcard
    rw [hsum, one_mul]
    have hge : (b : ℝ) ≤ 2 * ((b - 2 * a : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * (b - 2 * a))
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hb_pos]; linarith
  | s2 =>
    have hsc : (subsetCard .s2 : ℝ) = 1 := by norm_num [subsetCard]
    rw [hsc, mul_one]
    have hsum : ∑ k : Fin (1 * b), macF_S xorMac .s2 (p₁ k) p_unif = (b : ℝ) := by
      simp_rw [(xorMac_formulas _ _).2.1, hH_unif]; simp
    rw [hsum, one_mul, one_div_mul_eq_div, div_self hb_pos.ne']; norm_num
  | s12 =>
    have hsc : (subsetCard .s12 : ℝ) = 2 := by norm_num [subsetCard]
    rw [hsc]
    have hsum : ∑ k : Fin (1 * b), macF_S xorMac .s12 (p₁ k) p_unif = (b : ℝ) := by
      simp_rw [(xorMac_formulas _ _).2.2.1, hunif_z]; simp
    rw [hsum, one_mul]; field_simp [hb_pos.ne']; norm_num


end InfoTheory.PaperProofs.PartiallyAsynchronousMac
