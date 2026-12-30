import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.Transfer
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.PosteriorLineRank

/-!
# Theorem 2: non-activation

If `P` has a less-noisy decoupling certificate, then `S(P ⊗ Q) = S(Q)` for every finite source `Q`.

* `prodSource P Q`: Alice observes `(X, X')`, Bob `(Y, Y')`, Eve `(Z, Z')`.
* `secretKeyCapacity_le_prod`: `S(Q) ≤ S(P ⊗ Q)` for every `P` (no assumed input).
* `lessNoisy_prod`: `W ⊗ W' ⪰ V ⊗ W'` on `Ω × Ω'` when `W ⪰ V` on `Ω`.
* `secretKeyCapacity_prod_of_certificate`: **Theorem 2** (given `GA_publicMessage`,
  `GA_randomize`).
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

variable {X Y Z X' Y' Z' J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y']
  [Fintype Z'] [Fintype J]

/-- `P ⊗ Q`. -/
def prodSource (P : ProbDist (X × Y × Z)) (Q : ProbDist (X' × Y' × Z')) :
    ProbDist ((X × X') × (Y × Y') × (Z × Z')) where
  pmf w := P.pmf (w.1.1, w.2.1.1, w.2.2.1) * Q.pmf (w.1.2, w.2.1.2, w.2.2.2)
  nonneg w := mul_nonneg (P.nonneg _) (Q.nonneg _)
  sum_one := by
    let e : ((X × X') × (Y × Y') × (Z × Z')) ≃ (X × Y × Z) × (X' × Y' × Z') :=
      { toFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        invFun := fun p => ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc ∑ w : (X × X') × (Y × Y') × (Z × Z'), P.pmf (w.1.1, w.2.1.1, w.2.2.1) * Q.pmf (w.1.2, w.2.1.2, w.2.2.2)
        = ∑ w, (fun p : (X × Y × Z) × (X' × Y' × Z') => P.pmf p.1 * Q.pmf p.2) (e w) := rfl
      _ = ∑ p : (X × Y × Z) × (X' × Y' × Z'), P.pmf p.1 * Q.pmf p.2 :=
          e.sum_comp fun p : (X × Y × Z) × (X' × Y' × Z') => P.pmf p.1 * Q.pmf p.2
      _ = 1 := (P.prod Q).sum_one

lemma pxy_prodSource (P : ProbDist (X × Y × Z)) (Q : ProbDist (X' × Y' × Z')) (x : X) (x' : X')
    (y : Y) (y' : Y') :
    pxy (prodSource P Q) ((x, x'), (y, y')) = pxy P (x, y) * pxy Q (x', y') := by
  show ∑ z : Z × Z', P.pmf (x, y, z.1) * Q.pmf (x', y', z.2) = _
  unfold pxy
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- The product channel on `(X × X') × (Y × Y')`. -/
def prodChan {O O' : Type} [Fintype O] [Fintype O'] (T : DMC (X × Y) O) (T' : DMC (X' × Y') O') :
    DMC ((X × X') × (Y × Y')) (O × O') where
  trans s o := T.trans (s.1.1, s.2.1) o.1 * T'.trans (s.1.2, s.2.2) o.2
  nonneg s o := mul_nonneg (T.nonneg _ _) (T'.nonneg _ _)
  sum_one s := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, T'.sum_one, mul_one, T.sum_one]

lemma isEveChannel_prod (P : ProbDist (X × Y × Z)) (Q : ProbDist (X' × Y' × Z'))
    {W : DMC (X × Y) Z} {W' : DMC (X' × Y') Z'} (hW : IsEveChannel P W) (hW' : IsEveChannel Q W') :
    IsEveChannel (prodSource P Q) (prodChan W W') := by
  rintro ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩
  rw [pxy_prodSource]
  show P.pmf (x, y, z) * Q.pmf (x', y', z') =
    pxy P (x, y) * pxy Q (x', y') * (W.trans (x, y) z * W'.trans (x', y') z')
  rw [hW, hW']; ring

/-- **Product comparison.** `W ⊗ W' ⪰ V ⊗ W'` on `Ω × Ω'`. -/
theorem lessNoisy_prod (P : ProbDist (X × Y × Z)) (Q : ProbDist (X' × Y' × Z'))
    {W : DMC (X × Y) Z} {V : DMC (X × Y) J} (W' : DMC (X' × Y') Z')
    (h : LessNoisyOn (fun s => 0 < pxy P s) W V) :
    LessNoisyOn (fun s => 0 < pxy (prodSource P Q) s) (prodChan W W') (prodChan V W') := by
  intro K _ R hR
  rw [mutualInfo_eq_sub, mutualInfo_eq_sub, outJoint_fst_entropy R (prodChan V W') (prodChan W W'),
    ivsk_condEntropy_eq, ivsk_condEntropy_eq]
  suffices hcol : ∑ o, colEnt (fun k => (outJoint R (prodChan W W')).pmf (k, o)) ≤
      ∑ o, colEnt (fun k => (outJoint R (prodChan V W')).pmf (k, o)) by linarith
  -- the unnormalized input law given `Z' = z'`
  let B : Z' → K → X × Y → ℝ := fun z' k s =>
    ∑ x', ∑ y', R.pmf (k, ((s.1, x'), (s.2, y'))) * W'.trans (x', y') z'
  have key : ∀ {O : Type} [Fintype O] (T : DMC (X × Y) O) k o z',
      (outJoint R (prodChan T W')).pmf (k, (o, z')) = ∑ s, B z' k s * T.trans s o := by
    intro O _ T k o z'
    show ∑ s : (X × X') × (Y × Y'), R.pmf (k, s) *
      (T.trans (s.1.1, s.2.1) o * W'.trans (s.1.2, s.2.2) z') = _
    simp only [Fintype.sum_prod_type, B, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x' _ =>
      Finset.sum_congr rfl fun y' _ => by ring
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun z' _ => ?_
  simp only [key]
  refine lessNoisyOn_column h K (B z') (fun k s => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (R.nonneg _) (W'.nonneg _ _)) (fun k s hs => ?_)
  refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
  rw [hR k _ ?_, zero_mul]
  show ¬ 0 < pxy (prodSource P Q) ((s.1, x'), (s.2, y'))
  rw [pxy_prodSource, show ((s.1, s.2) : X × Y) = s from rfl,
    le_antisymm (not_lt.mp hs) (pxy_nonneg P s), zero_mul]
  exact lt_irrefl _

/-! ## `S(Q) ≤ S(P ⊗ Q)` -/

/-- `Z'` together with an independent `Z ~ P_Z`. -/
def addNoise (P : ProbDist (X × Y × Z)) (W' : DMC (X' × Y') Z') : DMC (X' × Y') (Z × Z') where
  trans s o := pz P o.1 * W'.trans s o.2
  nonneg s o := mul_nonneg (pz_nonneg P _) (W'.nonneg _ _)
  sum_one s := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, W'.sum_one, mul_one, pz_sum]

/-- Adjoining an independent source does not decrease the capacity. -/
theorem secretKeyCapacity_le_prod (P : ProbDist (X × Y × Z)) (Q : ProbDist (X' × Y' × Z')) :
    secretKeyCapacity Q ≤ secretKeyCapacity (prodSource P Q) := by
  classical
  have hW' := isEveChannel_eveVersion Q
  set W' := eveVersion Q
  have hLN : LessNoisyOn (fun s => 0 < pxy Q s) W' (addNoise P W') := by
    intro K _ R hR
    rw [mutualInfo_eq_sub, mutualInfo_eq_sub, outJoint_fst_entropy R (addNoise P W') W',
      ivsk_condEntropy_eq, ivsk_condEntropy_eq]
    have h1 : ∀ z z', colEnt (fun k => (outJoint R (addNoise P W')).pmf (k, (z, z'))) =
        pz P z * colEnt (fun k => (outJoint R W').pmf (k, z')) := by
      intro z z'
      rw [← colEnt_smul (pz_nonneg P z) _ (fun k => (outJoint R W').nonneg _)]
      refine colEnt_congr fun k => ?_
      show ∑ s, R.pmf (k, s) * (pz P z * W'.trans s z') = pz P z * ∑ s, R.pmf (k, s) * W'.trans s z'
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [Fintype.sum_prod_type]
    simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul, pz_sum, one_mul]
    exact le_rfl
  refine (secretKeyCapacity_le_of_lessNoisy Q W' (addNoise P W') hW' hLN).trans ?_
  have h := secretKeyCapacity_map_le (prodSource P Q) (fun x => x.2) (fun y => y.2)
    (fun z => z) (fun z => z) fun _ => rfl
  refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
  refine Known.Operational.probDist_eq_of_pmf fun ⟨x', y', z, z'⟩ => ?_
  rw [ivsk_map_pmf]
  show pxy Q (x', y') * (pz P z * W'.trans (x', y') z') = _
  have e1 : pxy Q (x', y') * (pz P z * W'.trans (x', y') z') = pz P z * Q.pmf (x', y', z') := by
    rw [hW']; ring
  rw [e1, pz_eq_sum2, Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x']
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y']
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single z']
        · rw [if_pos rfl]; rfl
        · intro a _ ha; exact if_neg fun hh => ha (by simp only [Prod.mk.injEq] at hh; exact hh.2.2.2)
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ =>
          if_neg fun hh => ha (by simp only [Prod.mk.injEq] at hh; exact hh.2.2.1)
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        if_neg fun hh => ha (by simp only [Prod.mk.injEq] at hh; exact hh.2.1)
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ =>
        if_neg fun hh => ha (by simp only [Prod.mk.injEq] at hh; exact hh.1)
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-! ## `S(P_J ⊗ Q) ≤ S(Q)`: public simulation of a decoupled source -/

/-- A shared public variable `J ~ π` independent of `Q`, known to all three parties. -/
noncomputable def publicSource (Q : ProbDist (X' × Y' × Z')) (π : ProbDist J) :
    ProbDist ((X' × J) × (Y' × J) × (Z' × J)) :=
  (Q.prod π).map fun w => ((w.1.1, w.2), (w.1.2.1, w.2), (w.1.2.2, w.2))

lemma publicSource_le (h2 : GA_publicMessage) (h5 : GA_randomize) (Q : ProbDist (X' × Y' × Z'))
    (π : ProbDist J) : secretKeyCapacity (publicSource Q π) ≤ secretKeyCapacity Q := by
  classical
  let one : ProbDist Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  refine le_trans ?_ (h5 _ _ _ _ _ Q π one)
  refine le_trans ?_ ((h2 _ _ _ J (randomized Q π one)).1 fun x => x.2)
  have h := secretKeyCapacity_map_le (announceA (randomized Q π one) fun x => x.2)
    (fun x => (x.1.1, x.2)) (fun y => (y.1.1, y.2)) (fun z => z) (fun z => z) fun _ => rfl
  refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
  unfold announceA randomized publicSource
  rw [map_comp_eq, map_comp_eq]
  refine Known.Operational.probDist_eq_of_pmf fun c => ?_
  refine ivsk_map_pmf_equiv ((Equiv.refl _).prodCongr (Equiv.prodPUnit J).symm) _ _ (fun s => ?_)
    _ _ (fun s => ?_) c
  swap
  · rfl
  show Q.pmf s.1 * π.pmf s.2 = Q.pmf s.1 * (π.pmf s.2 * 1)
  ring

/-- Conditional laws `P_{X|J=j}` (with an arbitrary default `ρ` where `P_J(j) = 0`). -/
noncomputable def condChan {A : Type} [Fintype A] [Fintype X'] [DecidableEq X']
    (ρ : ProbDist A) (m : A → J → ℝ) (hm : ∀ a j, 0 ≤ m a j) :
    DMC (X' × J) (A × X') where
  trans s o := (if o.2 = s.1 then 1 else 0) *
    (if ∑ a, m a s.2 = 0 then ρ.pmf o.1 else m o.1 s.2 / ∑ a, m a s.2)
  nonneg s o := by
    refine mul_nonneg (by split_ifs <;> norm_num) ?_
    split_ifs
    · exact ρ.nonneg _
    · exact div_nonneg (hm _ _) (Finset.sum_nonneg fun a _ => hm a _)
  sum_one s := by
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs with h
    · exact ρ.sum_one
    · rw [← Finset.sum_div, div_self h]

/-- `S(P_J ⊗ Q) ≤ S(Q)` when `X ⊥ Y | J`. -/
theorem decoupled_prod_le (h2 : GA_publicMessage) (h5 : GA_randomize) (P : ProbDist (X × Y × Z))
    (V : DMC (X × Y) J) (hD : IsDecoupling P V) (Q : ProbDist (X' × Y' × Z')) :
    secretKeyCapacity (prodSource (certSource P V) Q) ≤ secretKeyCapacity Q := by
  classical
  set PJ := certSource P V with hPJ
  let π : ProbDist J := ⟨pz PJ, pz_nonneg PJ, pz_sum PJ⟩
  refine le_trans ?_ (publicSource_le h2 h5 Q π)
  let mA : X → J → ℝ := fun x j => ∑ y, certJoint P V x y j
  let mB : Y → J → ℝ := fun y j => ∑ x, certJoint P V x y j
  have hmA : ∀ x j, 0 ≤ mA x j := fun x j => Finset.sum_nonneg fun y _ => certJoint_nonneg P V x y j
  have hmB : ∀ y j, 0 ≤ mB y j := fun y j => Finset.sum_nonneg fun x _ => certJoint_nonneg P V x y j
  have hπ : ∀ j, π.pmf j = ∑ x, ∑ y, certJoint P V x y j := fun j => pz_eq_sum2 PJ j
  have hA1 : ∀ j, ∑ x, mA x j = π.pmf j := fun j => (hπ j).symm
  have hB1 : ∀ j, ∑ y, mB y j = π.pmf j := fun j => by rw [hπ, Finset.sum_comm]
  let ρX : ProbDist X := ⟨pX P, pX_nonneg P, pX_sum P⟩
  let ρY : ProbDist Y := ⟨pY P, pY_nonneg P, pY_sum P⟩
  let A := condChan (X' := X') ρX mA hmA
  let B := condChan (X' := Y') ρY mB hmB
  refine le_trans ?_ (secretKeyCapacity_channel_le h5 (publicSource Q π) A B)
  have h := secretKeyCapacity_map_le (channelSource (publicSource Q π) A B) (fun x => x)
    (fun y => y) (fun z => (z.2, z.1)) (fun z => (z.2, z.1)) fun _ => rfl
  refine le_of_eq_of_le (congrArg secretKeyCapacity ?_) h
  refine Known.Operational.probDist_eq_of_pmf fun ⟨⟨x, x'⟩, ⟨y, y'⟩, ⟨j, z'⟩⟩ => ?_
  -- the relabelled channel source
  have hrel : ((channelSource (publicSource Q π) A B).map
      (fun w => (w.1, w.2.1, (w.2.2.2, w.2.2.1)))).pmf ((x, x'), (y, y'), (j, z')) =
      (channelSource (publicSource Q π) A B).pmf ((x, x'), (y, y'), (z', j)) := by
    rw [ivsk_map_pmf, Finset.sum_eq_single ((x, x'), (y, y'), (z', j))]
    · rw [if_pos rfl]
    · rintro ⟨a, b, c1, c2⟩ _ hne
      refine if_neg fun hh => hne ?_
      simp only [Prod.mk.injEq] at hh ⊢
      exact ⟨hh.1, hh.2.1, hh.2.2.2, hh.2.2.1⟩
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [hrel]
  have hpub : ∀ (a : X' × J) (b : Y' × J), (publicSource Q π).pmf (a, b, (z', j)) =
      if a.2 = j ∧ b.2 = j then Q.pmf (a.1, b.1, z') * π.pmf j else 0 := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    unfold publicSource
    rw [ivsk_map_pmf, Finset.sum_eq_single ((a1, b1, z'), j)]
    · by_cases hh : a2 = j ∧ b2 = j
      · rw [if_pos hh, if_pos (by rw [hh.1, hh.2])]; rfl
      · rw [if_neg hh, if_neg]
        intro hc
        simp only [Prod.mk.injEq] at hc
        exact hh ⟨hc.1.2.symm, hc.2.1.2.symm⟩
    · rintro ⟨⟨u, v, w⟩, i⟩ _ hne
      refine if_neg fun hc => hne ?_
      simp only [Prod.mk.injEq] at hc ⊢
      exact ⟨⟨hc.1.1, hc.2.1.1, hc.2.2.1⟩, hc.2.2.2⟩
    · intro hh; exact absurd (Finset.mem_univ _) hh
  show PJ.pmf (x, y, j) * Q.pmf (x', y', z') = ∑ a : X' × J, ∑ b : Y' × J,
    (publicSource Q π).pmf (a, b, (z', j)) * A.trans a (x, x') * B.trans b (y, y')
  rw [Finset.sum_eq_single (x', j)]
  · rw [Finset.sum_eq_single (y', j)]
    · rw [hpub, if_pos ⟨rfl, rfl⟩]
      show certJoint P V x y j * Q.pmf (x', y', z') = Q.pmf (x', y', z') * π.pmf j *
        ((if x' = x' then 1 else 0) *
          (if ∑ a, mA a j = 0 then ρX.pmf x else mA x j / ∑ a, mA a j)) *
        ((if y' = y' then 1 else 0) *
          (if ∑ a, mB a j = 0 then ρY.pmf y else mB y j / ∑ a, mB a j))
      rw [if_pos rfl, if_pos rfl, hA1, hB1]
      by_cases h0 : π.pmf j = 0
      · have hz : certJoint P V x y j = 0 := by
          have h1 := h0
          rw [hπ] at h1
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => Finset.sum_nonneg fun y' _ =>
            certJoint_nonneg P V x' y' j)).1 h1 x (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => certJoint_nonneg P V x y' j)).1 h2 y
            (Finset.mem_univ _)
        rw [hz, h0]; ring
      · rw [if_neg h0, if_neg h0]
        have hd := hD x y j
        rw [← hπ] at hd
        have hd' : certJoint P V x y j * π.pmf j = mA x j * mB y j := hd
        field_simp
        linear_combination Q.pmf (x', y', z') * hd'
    · rintro ⟨b1, b2⟩ _ hne
      by_cases hb : b2 = j
      · have hb1 : ¬ y' = b1 := fun hh => hne (by rw [hh, hb])
        have : B.trans (b1, b2) (y, y') = 0 := by
          show (if y' = b1 then (1 : ℝ) else 0) * _ = 0
          rw [if_neg hb1, zero_mul]
        rw [this, mul_zero]
      · rw [hpub, if_neg fun hh => hb hh.2]; ring
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rintro ⟨a1, a2⟩ _ hne
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : a2 = j
    · have hb1 : ¬ x' = a1 := fun hh => hne (by rw [hh, hb])
      have : A.trans (a1, a2) (x, x') = 0 := by
        show (if x' = a1 then (1 : ℝ) else 0) * _ = 0
        rw [if_neg hb1, zero_mul]
      rw [this]; ring
    · rw [hpub, if_neg fun hh => hb hh.1]; ring
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- **Theorem 2 (non-activation).** If `P` has a less-noisy decoupling certificate, then
    `S(P ⊗ Q) = S(Q)` for every finite source `Q`. -/
theorem secretKeyCapacity_prod_of_certificate (h2 : GA_publicMessage) (h5 : GA_randomize)
    (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) (hV : IsCertificate P V)
    (Q : ProbDist (X' × Y' × Z')) :
    secretKeyCapacity (prodSource P Q) = secretKeyCapacity Q := by
  obtain ⟨W, hW, hLN, hD⟩ := hV
  refine le_antisymm ?_ (secretKeyCapacity_le_prod P Q)
  have hW' := isEveChannel_eveVersion Q
  refine (secretKeyCapacity_le_of_lessNoisy (prodSource P Q) (prodChan W (eveVersion Q))
    (prodChan V (eveVersion Q)) (isEveChannel_prod P Q hW hW')
    (lessNoisy_prod P Q (eveVersion Q) hLN)).trans ?_
  refine le_trans (le_of_eq (congrArg secretKeyCapacity ?_)) (decoupled_prod_le h2 h5 P V hD Q)
  refine Known.Operational.probDist_eq_of_pmf fun ⟨⟨x, x'⟩, ⟨y, y'⟩, ⟨j, z'⟩⟩ => ?_
  show pxy (prodSource P Q) ((x, x'), (y, y')) *
    (V.trans (x, y) j * (eveVersion Q).trans (x', y') z') =
    pxy P (x, y) * V.trans (x, y) j * Q.pmf (x', y', z')
  rw [pxy_prodSource, hW']; ring

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
