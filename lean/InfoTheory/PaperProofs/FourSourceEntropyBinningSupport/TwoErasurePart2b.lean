import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.SourceChannelTools

/-!
# Mutual-Information Curve Properties & Lemma 2 (`blackwell_contact_set_nesting`)

Proves:
1. Convexity, compactness (`|U| ≤ |X| + 2`), and `1`-Lipschitz convexity of the lower boundary
   `ℓ(t)` of the mutual-information curve `K = { (I(U; X), I(U; Y)) | U - X - Y }`.
2. **Lemma 2 (`lem:blackwell`)**: One-dimensional Blackwell contact-set nesting for binary
   `X ~ Bern(p)` (`0 < p < 1`) and arbitrary finite channel `W : Channel Bool Y`.
-/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Properties of `mutualInfoCurve` and `lowerBoundary` -/

/-- `(0, 0) ∈ mutualInfoCurve PX W` (via `U = Unit`). -/
lemma zero_mem_mutualInfoCurve {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) :
    ((0 : ℝ), (0 : ℝ)) ∈ mutualInfoCurve PX W := by
  refine ⟨Unit, inferInstance, fun _ => pointMass (), ?_⟩
  ext <;> dsimp only <;>
    rw [mutualInfo_eq_shannon_sub_cond']
  · have h1 : shannonEntropy ((coupleAux (jointOfChannel PX W) (fun _ => pointMass ())).map (fun t => (t.1, t.2.1))).fst = 0 := by
      apply le_antisymm _ (shannonEntropy_nonneg _)
      calc _ ≤ log2 (Fintype.card Unit : ℝ) := shannonEntropy_le_log2_card _
        _ = 0 := by simp [log2]
    have h2 : condEntropy ((coupleAux (jointOfChannel PX W) (fun _ => pointMass ())).map (fun t => (t.1, t.2.1))) = 0 := by
      apply le_antisymm _ (condEntropy_nonneg _)
      exact le_trans (condEntropy_le_shannonEntropy _) h1.le
    linarith
  · have h1 : shannonEntropy ((coupleAux (jointOfChannel PX W) (fun _ => pointMass ())).map (fun t => (t.1, t.2.2))).fst = 0 := by
      apply le_antisymm _ (shannonEntropy_nonneg _)
      calc _ ≤ log2 (Fintype.card Unit : ℝ) := shannonEntropy_le_log2_card _
        _ = 0 := by simp [log2]
    have h2 : condEntropy ((coupleAux (jointOfChannel PX W) (fun _ => pointMass ())).map (fun t => (t.1, t.2.2))) = 0 := by
      apply le_antisymm _ (condEntropy_nonneg _)
      exact le_trans (condEntropy_le_shannonEntropy _) h1.le
    linarith

/-- `(H(PX), I(X; Y)) ∈ mutualInfoCurve PX W` (via `U = X`, `Q = detChannel id`). -/
lemma top_mem_mutualInfoCurve {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (PX : ProbDist X) (W : Channel X Y) :
    (shannonEntropy PX, mutualInfo (jointOfChannel PX W)) ∈ mutualInfoCurve PX W := by
  classical
  refine ⟨X, inferInstance, detChannel id, ?_⟩
  ext
  · dsimp only
    have hm : (coupleAux (jointOfChannel PX W) (detChannel id)).map (fun t => (t.1, t.2.1)) =
        PX.map (fun x => (x, x)) := by
      apply ProbDist.ext_pmf; funext ⟨x₁, x₂⟩
      dsimp only [ProbDist.map, coupleAux, jointOfChannel, detChannel, pointMass]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂]
        · by_cases h : x₁ = x₂
          · subst h; simp only [id, ↓reduceIte, one_mul, ← Finset.mul_sum, (W x₁).sum_one, mul_one]
            rw [Finset.sum_eq_single x₁]
            · simp
            · intro x' _ hne; simp [hne]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · trans (0 : ℝ)
            · exact Finset.sum_eq_zero fun _ _ => by simp [id, h]
            · symm; refine Finset.sum_eq_zero fun x' _ => ?_
              rw [if_neg]; intro heq; exact h ((Prod.mk.inj heq).1.symm.trans (Prod.mk.inj heq).2)
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hm, mutualInfo_eq_shannon_sub_cond', condEntropy_self_eq_zero, sub_zero]
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    symm; change shannonEntropy (PX.map id) = shannonEntropy PX
    rw [map_id_eq]
  · dsimp only
    have hm : (coupleAux (jointOfChannel PX W) (detChannel id)).map (fun t => (t.1, t.2.2)) =
        jointOfChannel PX W := by
      apply ProbDist.ext_pmf; funext ⟨x, y⟩
      dsimp only [ProbDist.map, coupleAux, jointOfChannel, detChannel, pointMass]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp [id]
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [id, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hm]

/-- Basic bounds on any `(t, u) ∈ mutualInfoCurve PX W`: `0 ≤ u ≤ t ≤ H(PX)` and `u ≤ I(X; Y)`. -/
lemma mutualInfoCurve_bounds {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) {t u : ℝ} (h : (t, u) ∈ mutualInfoCurve PX W) :
    0 ≤ t ∧ t ≤ shannonEntropy PX ∧ 0 ≤ u ∧ u ≤ t ∧ u ≤ mutualInfo (jointOfChannel PX W) := by
  rcases h with ⟨U, _, Q, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  let J := coupleAux (jointOfChannel PX W) Q
  have ht0 : 0 ≤ mutualInfo (J.map (fun t => (t.1, t.2.1))) := InfoTheory.Bridge.mutualInfo_nonneg _
  have hu0 : 0 ≤ mutualInfo (J.map (fun t => (t.1, t.2.2))) := InfoTheory.Bridge.mutualInfo_nonneg _
  have ht_le : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ shannonEntropy PX := by
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hfst : ((J.map (fun t => (t.1, t.2.1))).map Prod.swap).fst = PX := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      classical
      apply ProbDist.ext_pmf; funext x
      dsimp only [ProbDist.map, J, coupleAux, jointOfChannel, Function.comp_apply, Prod.swap]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]; refine (Finset.sum_eq_single x ?_ ?_).trans ?_
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [↓reduceIte]
        trans (∑ u : U, (Q x).pmf u) * (PX.pmf x * ∑ y : Y, (W x).pmf y)
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        · rw [(Q x).sum_one, (W x).sum_one, one_mul, mul_one]
    rw [hfst]; linarith [condEntropy_nonneg ((J.map (fun t => (t.1, t.2.1))).map Prod.swap)]
  -- DPI: I(U; Y) ≤ I(U; X) via InfoTheory.Bridge.mutualInfo_channel_right_le
  have hu_le_t : mutualInfo (J.map (fun t => (t.1, t.2.2))) ≤ mutualInfo (J.map (fun t => (t.1, t.2.1))) := by
    classical
    let Wd : DMC X Y := { trans := fun x y => (W x).pmf y, nonneg := fun x y => (W x).nonneg y, sum_one := fun x => (W x).sum_one }
    have hdpi := InfoTheory.Bridge.mutualInfo_channel_right_le (J.map (fun t => (t.1, t.2.1))) Wd
    have hJe : ((InfoTheory.Bridge.dmcLiftRight (α := U) Wd).joint (J.map (fun t => (t.1, t.2.1)))).snd =
        J.map (fun t => (t.1, t.2.2)) := by
      apply ProbDist.ext_pmf; funext ⟨u, y⟩
      simp only [InfoTheory.Bridge.dmcLiftRight, ProbDist.snd, DMC.joint, ProbDist.map, J, coupleAux, jointOfChannel, Wd]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ u' : U, ∑ x : X,
          (∑ t : U × X × Y, if (t.1, t.2.1) = (u', x) then PX.pmf t.2.1 * (W t.2.1).pmf t.2.2 * (Q t.2.1).pmf t.1 else 0) *
            (if u' = u then (W x).pmf y else 0) =
          if u' = u then ∑ x : X, PX.pmf x * (W x).pmf y * (Q x).pmf u else 0 := fun u' => by
        by_cases hu : u' = u
        · subst hu; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u']
          · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_one, mul_one]; ring
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u'' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hu]
      refine (Finset.sum_congr rfl fun y' _ => by simpa only [Prod.mk.injEq] using hinner y').trans ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hJe]; exact hdpi
  -- DPI: I(U; Y) ≤ I(X; Y) via mutualInfo_channel_right_le on (Y, X) with Q!
  have hu_le_XY : mutualInfo (J.map (fun t => (t.1, t.2.2))) ≤ mutualInfo (jointOfChannel PX W) := by
    classical
    let Qd : DMC X U := { trans := fun x u => (Q x).pmf u, nonneg := fun x u => (Q x).nonneg u, sum_one := fun x => (Q x).sum_one }
    have hdpi := InfoTheory.Bridge.mutualInfo_channel_right_le ((jointOfChannel PX W).map Prod.swap) Qd
    rw [← mutualInfo_comm' (jointOfChannel PX W)] at hdpi
    have hJe : ((InfoTheory.Bridge.dmcLiftRight (α := Y) Qd).joint ((jointOfChannel PX W).map Prod.swap)).snd =
        (J.map (fun t => (t.1, t.2.2))).map Prod.swap := by
      rw [InfoTheory.Bridge.map_comp_eq]
      apply ProbDist.ext_pmf; funext ⟨y, u⟩
      simp only [InfoTheory.Bridge.dmcLiftRight, ProbDist.snd, DMC.joint, ProbDist.map, J, coupleAux, jointOfChannel, Qd, Function.comp_apply, Prod.swap]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ y' : Y, ∑ x : X,
          (∑ p : X × Y, if (p.2, p.1) = (y', x) then PX.pmf p.1 * (W p.1).pmf p.2 else 0) *
            (if y' = y then (Q x).pmf u else 0) =
          if y' = y then ∑ x : X, (PX.pmf x * (W x).pmf y) * (Q x).pmf u else 0 := fun y' => by
        by_cases hy : y' = y
        · subst hy; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · dsimp only; rw [Finset.sum_eq_single y']
            · simp
            · intro y'' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hy]
      refine (Finset.sum_congr rfl fun y' _ => by simpa only [Prod.mk.injEq] using hinner y').trans ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · dsimp only; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [mutualInfo_comm' (J.map (fun t => (t.1, t.2.2))), ← hJe]; exact hdpi
  exact ⟨ht0, ht_le, hu0, hu_le_t, hu_le_XY⟩

/-- `mutualInfoCurve PX W` is convex (via time-sharing `U₁ ⊕ U₂`). -/
lemma mutualInfoCurve_convex {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) :
    Convex ℝ (mutualInfoCurve PX W) := by
  rintro ⟨t₁, u₁⟩ ⟨U₁, _, Q₁, h₁⟩ ⟨t₂, u₂⟩ ⟨U₂, _, Q₂, h₂⟩ a b ha hb hab
  rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
  rcases Prod.mk.inj h₂ with ⟨rfl, rfl⟩
  let Q : Channel X (U₁ ⊕ U₂) := fun x =>
    { pmf := fun s => match s with
        | Sum.inl u => a * (Q₁ x).pmf u
        | Sum.inr u => b * (Q₂ x).pmf u
      nonneg := fun s => by cases s <;> [exact mul_nonneg ha ((Q₁ x).nonneg _); exact mul_nonneg hb ((Q₂ x).nonneg _)]
      sum_one := by
        rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum, (Q₁ x).sum_one, (Q₂ x).sum_one]
        linarith }
  refine ⟨U₁ ⊕ U₂, inferInstance, Q, ?_⟩
  -- For any Z = X or Y, I(U; Z) = H(Z) - H(Z | U) and H(Z | U) = a H(Z | U₁) + b H(Z | U₂)!
  have hts : ∀ {Z : Type} [Fintype Z] (proj : X × Y → Z),
      mutualInfo ((coupleAux (jointOfChannel PX W) Q).map (fun t => (t.1, proj t.2))) =
      a * mutualInfo ((coupleAux (jointOfChannel PX W) Q₁).map (fun t => (t.1, proj t.2))) +
      b * mutualInfo ((coupleAux (jointOfChannel PX W) Q₂).map (fun t => (t.1, proj t.2))) := by
    intro Z _ proj
    classical
    have hrew : ∀ {U : Type} [Fintype U] (QU : Channel X U),
        mutualInfo ((coupleAux (jointOfChannel PX W) QU).map (fun t => (t.1, proj t.2))) =
        shannonEntropy ((jointOfChannel PX W).map proj) -
        condEntropy ((coupleAux (jointOfChannel PX W) QU).map (fun t => (proj t.2, t.1))) := fun QU => by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : ((coupleAux (jointOfChannel PX W) QU).map (fun t => (t.1, proj t.2))).map Prod.swap =
          (coupleAux (jointOfChannel PX W) QU).map (fun t => (proj t.2, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((coupleAux (jointOfChannel PX W) QU).map (fun t => (proj t.2, t.1))).fst =
          (jointOfChannel PX W).map proj := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        apply ProbDist.ext_pmf; funext z
        dsimp only [ProbDist.map, coupleAux, Function.comp_apply]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hz : proj xy = z
        · simp only [hz, ↓reduceIte]
          rw [← Finset.mul_sum, (QU xy.1).sum_one, mul_one]
        · simp [hz]
      rw [hsw, hfst]
    rw [hrew Q, hrew Q₁, hrew Q₂]
    -- Show condEntropy for Q equals a * condEntropy for Q₁ + b * condEntropy for Q₂ via condEntropy_eq_sum_slice_joint!
    let P_Q := (coupleAux (jointOfChannel PX W) Q).map (fun t => (proj t.2, t.1))
    let P_1 := (coupleAux (jointOfChannel PX W) Q₁).map (fun t => (proj t.2, t.1))
    let P_2 := (coupleAux (jointOfChannel PX W) Q₂).map (fun t => (proj t.2, t.1))
    have hP_inl : ∀ z u₁, P_Q.pmf (z, Sum.inl u₁) = a * P_1.pmf (z, u₁) := fun z u₁ => by
      dsimp only [P_Q, P_1, ProbDist.map, coupleAux, Q]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (Sum.inl u₁)]
      · dsimp only
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁
          (fun u' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        dsimp only
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => by by_cases h : proj xy = z <;> simp [h]; ring
      · intro s' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_inr : ∀ z u₂, P_Q.pmf (z, Sum.inr u₂) = b * P_2.pmf (z, u₂) := fun z u₂ => by
      dsimp only [P_Q, P_2, ProbDist.map, coupleAux, Q]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (Sum.inr u₂)]
      · dsimp only
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_eq_single u₂
          (fun u' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        dsimp only
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => by by_cases h : proj xy = z <;> simp [h]; ring
      · intro s' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd_inl : ∀ u₁, P_Q.snd.pmf (Sum.inl u₁) = a * P_1.snd.pmf u₁ := fun u₁ => by
      dsimp only [ProbDist.snd]; simp_rw [hP_inl, ← Finset.mul_sum]
    have hsnd_inr : ∀ u₂, P_Q.snd.pmf (Sum.inr u₂) = b * P_2.snd.pmf u₂ := fun u₂ => by
      dsimp only [ProbDist.snd]; simp_rw [hP_inr, ← Finset.mul_sum]
    obtain ⟨slQ, hslQ, hsumQ⟩ := condEntropy_eq_sum_slice_joint P_Q
    obtain ⟨sl1, hsl1, hsum1⟩ := condEntropy_eq_sum_slice_joint P_1
    obtain ⟨sl2, hsl2, hsum2⟩ := condEntropy_eq_sum_slice_joint P_2
    have hcond_eq : condEntropy P_Q = a * condEntropy P_1 + b * condEntropy P_2 := by
      rw [hsumQ, hsum1, hsum2, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [hsnd_inl]
        by_cases hpos : 0 < a * P_1.snd.pmf u₁
        · have ha_p : 0 < a := lt_of_le_of_ne ha (by rintro rfl; simp at hpos)
          have hu_p : 0 < P_1.snd.pmf u₁ := lt_of_le_of_ne (P_1.snd.nonneg _) (by rintro h; rw [← h] at hpos; simp at hpos)
          rw [mul_assoc]; congr 1; congr 1; congr 1; apply ProbDist.ext_pmf; funext z
          rw [hslQ (Sum.inl u₁) z (by rwa [hsnd_inl]), hsl1 u₁ z hu_p, hP_inl, hsnd_inl]
          exact mul_div_mul_left _ _ ha_p.ne'
        · have h0 : a * P_1.snd.pmf u₁ = 0 := le_antisymm (not_lt.mp hpos) (mul_nonneg ha (P_1.snd.nonneg _))
          rw [h0, zero_mul, ← mul_assoc, h0, zero_mul]
      · refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [hsnd_inr]
        by_cases hpos : 0 < b * P_2.snd.pmf u₂
        · have hb_p : 0 < b := lt_of_le_of_ne hb (by rintro rfl; simp at hpos)
          have hu_p : 0 < P_2.snd.pmf u₂ := lt_of_le_of_ne (P_2.snd.nonneg _) (by rintro h; rw [← h] at hpos; simp at hpos)
          rw [mul_assoc]; congr 1; congr 1; congr 1; apply ProbDist.ext_pmf; funext z
          rw [hslQ (Sum.inr u₂) z (by rwa [hsnd_inr]), hsl2 u₂ z hu_p, hP_inr, hsnd_inr]
          exact mul_div_mul_left _ _ hb_p.ne'
        · have h0 : b * P_2.snd.pmf u₂ = 0 := le_antisymm (not_lt.mp hpos) (mul_nonneg hb (P_2.snd.nonneg _))
          rw [h0, zero_mul, ← mul_assoc, h0, zero_mul]
    change shannonEntropy ((jointOfChannel PX W).map proj) - condEntropy P_Q =
      a * (shannonEntropy ((jointOfChannel PX W).map proj) - condEntropy P_1) +
      b * (shannonEntropy ((jointOfChannel PX W).map proj) - condEntropy P_2)
    rw [hcond_eq]
    have h1ab : 1 - a - b = 0 := by linarith
    calc shannonEntropy ((jointOfChannel PX W).map proj) - (a * condEntropy P_1 + b * condEntropy P_2)
        = (a + b) * shannonEntropy ((jointOfChannel PX W).map proj) - (a * condEntropy P_1 + b * condEntropy P_2) := by
          rw [hab, one_mul]
      _ = _ := by ring
  ext
  · dsimp only [Prod.smul_mk, Prod.fst_add, smul_eq_mul]
    exact (hts Prod.fst).symm
  · dsimp only [Prod.smul_mk, Prod.snd_add, smul_eq_mul]
    exact (hts Prod.snd).symm

/-- Carathéodory cardinality bound for `mutualInfoCurve PX W`: every `(t, u) ∈ mutualInfoCurve PX W`
    is attained by a channel `Q : Channel X (Fin (|X| + 2))`. -/
lemma mutualInfoCurve_card_bound {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) {t u : ℝ} (h : (t, u) ∈ mutualInfoCurve PX W) :
    ∃ Q : Channel X (Fin (Fintype.card X + 2)),
      let J := coupleAux (jointOfChannel PX W) Q
      (t, u) = (mutualInfo (J.map (fun t => (t.1, t.2.1))),
                mutualInfo (J.map (fun t => (t.1, t.2.2)))) := by
  classical
  rcases h with ⟨U, _, Q, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  let P0 : ProbDist (X × (∀ _ : Fin 1, Y)) :=
    (jointOfChannel PX W).map (fun xy => (xy.1, fun _ => xy.2))
  obtain ⟨μ, post, havg, hHX, hHY⟩ := source_posterior_decomp P0 Q
  -- Embed post u into ({x // x ≠ x₀} → ℝ) × ℝ × ℝ of finrank |X| + 1!
  haveI : Nonempty X := probDist_nonempty PX
  let x₀ := Classical.arbitrary X
  let E := ({x : X // x ≠ x₀} → ℝ) × ℝ × ℝ
  let embed : ProbDist X → E := fun q =>
    (fun x => q.pmf x.1, shannonEntropy q, shannonEntropy (pushforward q (sourceChannel P0 0)))
  let S : Set E := Set.range (fun u : U => embed (post u))
  let target : E := (fun x => PX.pmf x.1, ∑ u, μ.pmf u * shannonEntropy (post u),
    ∑ u, μ.pmf u * shannonEntropy (pushforward (post u) (sourceChannel P0 0)))
  have hP0_fst : P0.fst = PX := by
    dsimp only [P0]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    change (jointOfChannel PX W).map Prod.fst = PX
    rw [← fst_eq_map]; exact jointOfChannel_fst PX W
  have htarget_mem : target ∈ convexHull ℝ S := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨U, inferInstance, μ.pmf, fun u => embed (post u), μ.nonneg, μ.sum_one, fun u => ⟨u, rfl⟩, ?_⟩
    apply Prod.ext
    · funext ⟨x, hx⟩
      have h1 : (∑ i : U, μ.pmf i • embed (post i)).1 ⟨x, hx⟩ = ∑ i : U, μ.pmf i * (post i).pmf x := by
        rw [Prod.fst_sum, Finset.sum_apply]; rfl
      rw [h1, havg x, hP0_fst]
    · apply Prod.ext
      · rw [Prod.snd_sum, Prod.fst_sum]; rfl
      · rw [Prod.snd_sum, Prod.snd_sum]; rfl
  rw [convexHull_eq_union] at htarget_mem
  simp only [Set.mem_iUnion] at htarget_mem
  rcases htarget_mem with ⟨s, hs_sub, hs_ind, hs_mem⟩
  have hfinrank : Module.finrank ℝ E = Fintype.card X + 1 := by
    dsimp only [E]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      Fintype.card_subtype_compl, show Fintype.card {x : X // x = x₀} = 1 from Fintype.card_unique]
    have hpos : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
    omega
  have hcard : s.card ≤ Fintype.card X + 2 := by
    have h1 := hs_ind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    exact le_trans h1 (Nat.add_le_add_right (le_trans (Submodule.finrank_le _) hfinrank.le) 1)
  rw [Finset.convexHull_eq] at hs_mem
  rcases hs_mem with ⟨g, hg_nn, hg_sum, hg_eq⟩
  have hpre : ∀ e : s, ∃ u : U, embed (post u) = e.1 := fun e => hs_sub e.2
  choose pick hpick using hpre
  let N := Fintype.card X + 2
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let eS : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let wPad : Fin N → ℝ := fun i => if h : i.1 < s.card then g (eS ⟨i.1, h⟩).1 else 0
  let postPad : Fin N → ProbDist X := fun i => if h : i.1 < s.card then post (pick (eS ⟨i.1, h⟩)) else PX
  have hsum_pad : ∀ (φ1 : Fin N → ℝ) (φ2 : E → ℝ),
      (∀ (i : Fin N) (h : i.1 < s.card), φ1 i = φ2 (eS ⟨i.1, h⟩).1) →
      (∀ (i : Fin N), ¬ i.1 < s.card → φ1 i = 0) →
      ∑ i : Fin N, φ1 i = ∑ e ∈ s, φ2 e := fun φ1 φ2 hlt hge => by
    have h1 : ∑ i : Fin N, φ1 i = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < s.card), φ1 i := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => hge i (by simpa using hi)
    rw [h1, ← Finset.sum_attach (Finset.univ.filter (fun i : Fin N => i.1 < s.card)), ← Finset.sum_coe_sort s φ2]
    let eK : {i : Fin N // i ∈ Finset.univ.filter (fun i : Fin N => i.1 < s.card)} ≃ s :=
      { toFun := fun i => eS ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun e => ⟨⟨(eS.symm e).1, lt_of_lt_of_le (eS.symm e).2 hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eS.symm e).2⟩⟩
        left_inv := fun ⟨⟨i, hi⟩, h⟩ => by apply Subtype.ext; apply Fin.ext; simp
        right_inv := fun e => by simp }
    exact Fintype.sum_equiv eK _ _ fun ⟨i, hi⟩ => hlt i (Finset.mem_filter.mp hi).2
  have hwPad_nn : ∀ i, 0 ≤ wPad i := fun i => by dsimp only [wPad]; split_ifs with h; exact hg_nn _ (eS ⟨i.1, h⟩).2; exact le_rfl
  have hwPad_sum : ∑ i : Fin N, wPad i = 1 :=
    (hsum_pad wPad g (fun i h => dif_pos h) (fun i h => dif_neg h)).trans hg_sum
  have havgPad : ∀ x : X, ∑ i : Fin N, wPad i * (postPad i).pmf x = P0.fst.pmf x := fun x => by
    rw [hP0_fst]
    have hcoord : ∀ (y : X) (hy : y ≠ x₀), ∑ i : Fin N, wPad i * (postPad i).pmf y = PX.pmf y := fun y hy => by
      have hfst := congrFun (congrArg Prod.fst hg_eq) ⟨y, hy⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum, Prod.fst_sum, Finset.sum_apply] at hfst
      change ∑ e ∈ s, g e * e.1 ⟨y, hy⟩ = PX.pmf y at hfst
      rw [← hfst]; exact hsum_pad _ (fun e => g e * e.1 ⟨y, hy⟩)
        (fun i h => by
          dsimp only [wPad, postPad]; rw [dif_pos h, dif_pos h]
          have := congrFun (congrArg Prod.fst (hpick (eS ⟨i.1, h⟩))) ⟨y, hy⟩
          dsimp only [embed] at this; rw [this])
        (fun i h => by dsimp only [wPad]; rw [dif_neg h, zero_mul])
    by_cases hx : x = x₀
    · subst hx
      have hsum_all : ∀ q : ProbDist X, q.pmf x₀ = 1 - ∑ y : {y : X // y ≠ x₀}, q.pmf y.1 := fun q => by
        have h1 := q.sum_one
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at h1
        have h2 : ∑ y ∈ Finset.univ.erase x₀, q.pmf y = ∑ y : {y : X // y ≠ x₀}, q.pmf y.1 := by
          rw [← Finset.sum_attach (Finset.univ.erase x₀)]
          let eY : {y // y ∈ Finset.univ.erase x₀} ≃ {y : X // y ≠ x₀} :=
            { toFun := fun y => ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
              invFun := fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv eY _ _ (fun _ => rfl)
        linarith
      rw [hsum_all PX]
      simp_rw [hsum_all (postPad _), mul_sub, mul_one, Finset.sum_sub_distrib, hwPad_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun ⟨y, hy⟩ _ => hcoord y hy
    · exact hcoord x hx
  obtain ⟨Q', hH0', hHj'⟩ := exists_source_channel_of_convex_decomp P0 wPad hwPad_nn hwPad_sum postPad havgPad
  have hHX_eq : ∑ i : Fin N, wPad i * shannonEntropy (postPad i) = ∑ u, μ.pmf u * shannonEntropy (post u) := by
    have hs1 := congrArg (fun p => p.2.1) hg_eq
    rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum, Prod.snd_sum, Prod.fst_sum] at hs1
    change ∑ e ∈ s, g e * e.2.1 = ∑ u, μ.pmf u * shannonEntropy (post u) at hs1
    rw [← hs1]; exact hsum_pad _ (fun e => g e * e.2.1)
      (fun i h => by
        dsimp only [wPad, postPad]; rw [dif_pos h, dif_pos h]
        have := congrArg (fun p => p.2.1) (hpick (eS ⟨i.1, h⟩))
        dsimp only [embed] at this; rw [this])
      (fun i h => by dsimp only [wPad]; rw [dif_neg h, zero_mul])
  have hHY_eq : ∑ i : Fin N, wPad i * shannonEntropy (pushforward (postPad i) (sourceChannel P0 0)) =
      ∑ u, μ.pmf u * shannonEntropy (pushforward (post u) (sourceChannel P0 0)) := by
    have hs2 := congrArg (fun p => p.2.2) hg_eq
    rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum, Prod.snd_sum, Prod.snd_sum] at hs2
    change ∑ e ∈ s, g e * e.2.2 = ∑ u, μ.pmf u * shannonEntropy (pushforward (post u) (sourceChannel P0 0)) at hs2
    rw [← hs2]; exact hsum_pad _ (fun e => g e * e.2.2)
      (fun i h => by
        dsimp only [wPad, postPad]; rw [dif_pos h, dif_pos h]
        have := congrArg (fun p => p.2.2) (hpick (eS ⟨i.1, h⟩))
        dsimp only [embed] at this; rw [this])
      (fun i h => by dsimp only [wPad]; rw [dif_neg h, zero_mul])
  -- Connect P0 conditional entropies back to jointOfChannel PX W mutual informations!
  have hmi_of_P0 : ∀ {V : Type} [Fintype V] (QV : Channel X V),
      mutualInfo ((coupleAux (jointOfChannel PX W) QV).map (fun t => (t.1, t.2.1))) =
        shannonEntropy PX - condEntropy ((coupleAux P0 QV).map (fun t => (t.2.1, t.1))) ∧
      mutualInfo ((coupleAux (jointOfChannel PX W) QV).map (fun t => (t.1, t.2.2))) =
        shannonEntropy (pushforward PX W) - condEntropy ((coupleAux P0 QV).map (fun t => (t.2.2 0, t.1))) := fun {V} _ QV => by
    constructor
    · rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : ((coupleAux (jointOfChannel PX W) QV).map (fun t => (t.1, t.2.1))).map Prod.swap =
          (coupleAux P0 QV).map (fun t => (t.2.1, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]
        apply ProbDist.ext_pmf; funext ⟨x, v⟩
        have hLHS : ((coupleAux (jointOfChannel PX W) QV).map (Prod.swap ∘ fun t => (t.1, t.2.1))).pmf (x, v) =
            PX.pmf x * (QV x).pmf v := by
          dsimp only [ProbDist.map, coupleAux, jointOfChannel, Function.comp_apply, Prod.swap]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
          · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_one, mul_one]
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hRHS : ((coupleAux P0 QV).map (fun t => (t.2.1, t.1))).pmf (x, v) =
            PX.pmf x * (QV x).pmf v := by
          dsimp only [ProbDist.map, coupleAux, P0, jointOfChannel]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
          · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul]
              congr 1
              rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
              · dsimp only
                trans ∑ y : Y, PX.pmf x * (W x).pmf y
                · refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Finset.sum_eq_single (fun _ : Fin 1 => y)]
                  · simp
                  · intro ys _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · rw [← Finset.mul_sum, (W x).sum_one, mul_one]
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, hRHS]
      have hfst : ((coupleAux P0 QV).map (fun t => (t.2.1, t.1))).fst = PX := by
        rw [← hsw, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map, coupleAux, jointOfChannel, Function.comp_apply, Prod.swap]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]; refine (Finset.sum_eq_single x ?_ ?_).trans ?_
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [↓reduceIte]
          trans (∑ v : V, (QV x).pmf v) * (PX.pmf x * ∑ y : Y, (W x).pmf y)
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          · rw [(QV x).sum_one, (W x).sum_one, one_mul, mul_one]
      rw [hsw, hfst]
    · rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : ((coupleAux (jointOfChannel PX W) QV).map (fun t => (t.1, t.2.2))).map Prod.swap =
          (coupleAux P0 QV).map (fun t => (t.2.2 0, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]
        apply ProbDist.ext_pmf; funext ⟨y, v⟩
        have hLHS : ((coupleAux (jointOfChannel PX W) QV).map (Prod.swap ∘ fun t => (t.1, t.2.2))).pmf (y, v) =
            ∑ x : X, PX.pmf x * (W x).pmf y * (QV x).pmf v := by
          dsimp only [ProbDist.map, coupleAux, jointOfChannel, Function.comp_apply, Prod.swap]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
          · dsimp only; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hRHS : ((coupleAux P0 QV).map (fun t => (t.2.2 0, t.1))).pmf (y, v) =
            ∑ x : X, PX.pmf x * (W x).pmf y * (QV x).pmf v := by
          dsimp only [ProbDist.map, coupleAux, P0, jointOfChannel]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
          · dsimp only; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (fun _ : Fin 1 => y)]
            · dsimp only; simp only [↓reduceIte]; congr 1
              rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · dsimp only; rw [Finset.sum_eq_single y]
                · simp
                · intro y' _ hne; rw [if_neg]; intro heq; exact hne (congrFun (Prod.mk.inj heq).2 0)
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro ys _ hne; rw [if_neg]; intro heq; exact hne (funext fun i => by fin_cases i; exact (Prod.mk.inj heq).1)
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, hRHS]
      have hfst : ((coupleAux P0 QV).map (fun t => (t.2.2 0, t.1))).fst = pushforward PX W := by
        rw [← hsw, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        apply ProbDist.ext_pmf; funext y; dsimp only [ProbDist.map, coupleAux, jointOfChannel, pushforward, ProbDist.snd, Function.comp_apply, Prod.swap]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single y]
        · simp only [↓reduceIte, ← Finset.mul_sum, (QV x).sum_one, mul_one]
        · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsw, hfst]
  refine ⟨Q', ?_⟩
  ext
  · dsimp only; rw [(hmi_of_P0 Q).1, (hmi_of_P0 Q').1, hHX, hH0', hHX_eq]
  · dsimp only; rw [(hmi_of_P0 Q).2, (hmi_of_P0 Q').2, hHY 0, hHj' 0, hHY_eq]

end InfoTheory.PaperProofs.FourSourceEntropyBinning
