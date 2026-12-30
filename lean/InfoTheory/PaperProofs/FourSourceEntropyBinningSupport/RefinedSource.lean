import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Structural
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.SourceChannelTools
import Lean.Util.CollectAxioms

/-! Refining an input before a fixed observation channel, as used in Proposition 1(b). -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Splitting an input symbol into several representatives changes the support by the explicit
    input-entropy shift while preserving the observation channel through the projection. -/
theorem channelInputRefinement_support {m : ℕ} {A X : Type} {Y : Fin m → Type}
    [Fintype A] [Fintype X] [∀ j, Fintype (Y j)]
    (PA : ProbDist A) (φ : A → X) (W : Channel X (∀ j : Fin m, Y j))
    (w : Fin (m + 1) → ℝ) :
    let P := jointOfChannel (PA.map φ) W
    let P' := jointOfChannel PA (W ∘ φ)
    kSourceSupport P' w = kSourceSupport P w + condEntropy (PA.map fun a => (a, φ a)) * max (w 0) 0 := by
  classical
  intro P P'
  let PX := PA.map φ
  let QA : Channel X A := fun x =>
    if hx : 0 < PX.pmf x then
      { pmf := fun a => (if φ a = x then PA.pmf a else 0) / PX.pmf x
        nonneg := fun a => div_nonneg (by split_ifs <;> first | exact PA.nonneg a | exact le_rfl) hx.le
        sum_one := by
          rw [← Finset.sum_div]
          change PX.pmf x / PX.pmf x = 1
          exact div_self hx.ne' }
    else PA
  have hQA (x : X) (a : A) :
      PX.pmf x * (QA x).pmf a = if φ a = x then PA.pmf a else 0 := by
    by_cases hx : 0 < PX.pmf x
    · dsimp only [QA]; rw [dif_pos hx]
      dsimp only
      rw [mul_div_cancel₀ _ hx.ne']
    · have hx0 : PX.pmf x = 0 := le_antisymm (not_lt.mp hx) (PX.nonneg x)
      rw [hx0, zero_mul]
      apply le_antisymm
      · split_ifs <;> first | exact PA.nonneg a | exact le_rfl
      · have hsum : (if φ a = x then PA.pmf a else 0) ≤ PX.pmf x :=
          Finset.single_le_sum (fun b _ => show 0 ≤ (if φ b = x then PA.pmf b else 0) by
            split_ifs <;> first | exact PA.nonneg b | exact le_rfl)
            (Finset.mem_univ a)
        simpa only [hx0] using hsum
  have hJ : P'.map (fun t => (t.1, φ t.1, t.2)) = coupleAux P QA := by
    apply ProbDist.ext_pmf; funext ⟨a, x, y⟩
    change (P'.map (fun t => (t.1, φ t.1, t.2))).pmf (a, x, y) =
      PX.pmf x * (W x).pmf y * (QA x).pmf a
    rw [mul_right_comm, hQA]
    dsimp only [ProbDist.map]
    rw [Finset.sum_eq_single (a, y)]
    · by_cases h : φ a = x
      · subst x
        simp [P', jointOfChannel]
      · have hkey : (a, φ a, y) ≠ (a, x, y) := fun h' => h (Prod.mk.inj (Prod.mk.inj h').2).1
        simp only [if_neg h, if_neg hkey, zero_mul]
    · intro ay _ hne
      have hkey : (ay.1, φ ay.1, ay.2) ≠ (a, x, y) := fun h =>
        hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
      simp only [if_neg hkey]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hproj : P'.map (fun t => (φ t.1, t.2)) = P := by
    have hm := coupleAux_marg P QA
    rw [← hJ, InfoTheory.Bridge.map_comp_eq] at hm
    exact hm
  have hAX : P'.map (fun t => (t.1, φ t.1)) = PA.map (fun a => (a, φ a)) := by
    calc _ = P'.fst.map (fun a => (a, φ a)) := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      _ = _ := by dsimp only [P']; rw [jointOfChannel_fst]
  have hmarkov : IsMarkovChain (P'.map (fun t => (t.1, φ t.1, t.2))) := by
    rw [hJ]; exact coupleAux_isMarkovChain P QA
  have h := (source_refinement_exact P' φ hmarkov).2 w
  simpa only [hproj, hAX] using h

/-- The conditionally independent joint observation channel determined by its component rows. -/
def independentObservation {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (W : ∀ j, Channel X (Y j)) : Channel X (∀ j, Y j) :=
  fun x =>
    { pmf := fun y => ∏ j, (W j x).pmf (y j)
      nonneg := fun y => Finset.prod_nonneg fun j _ => (W j x).nonneg (y j)
      sum_one := by
        rw [← Fintype.prod_sum (fun j y => (W j x).pmf y)]
        simp only [ProbDist.sum_one, Finset.prod_const_one] }

/-- Conditionally independent coupling `P_ci` with the exact same pairwise marginals `P_{X, Y_j}` as `P`. -/
def independentObservationCoupling {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : ProbDist (X × (∀ j : Fin m, Y j)) where
  pmf := fun t => P.fst.pmf t.1 * ∏ j : Fin m, (sourceChannel P j t.1).pmf (t.2 j)
  nonneg := fun t => mul_nonneg (P.fst.nonneg t.1) (Finset.prod_nonneg fun j _ => (sourceChannel P j t.1).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X, ∑ y : (∀ j : Fin m, Y j), P.fst.pmf x * ∏ j : Fin m, (sourceChannel P j x).pmf (y j) =
        P.fst.pmf x := fun x => by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun j yj => (sourceChannel P j x).pmf yj)]
      simp [ProbDist.sum_one]
    simp_rw [hinner]; exact P.fst.sum_one

lemma independentObservationCoupling_fst {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    (independentObservationCoupling P).fst = P.fst := by
  apply ProbDist.ext_pmf; funext x
  change ∑ y : (∀ j : Fin m, Y j), P.fst.pmf x * ∏ j : Fin m, (sourceChannel P j x).pmf (y j) = P.fst.pmf x
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun j yj => (sourceChannel P j x).pmf yj)]
  simp [ProbDist.sum_one]

lemma independentObservationCoupling_marg {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (j : Fin m) :
    (independentObservationCoupling P).map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) := by
  classical
  rw [sourceChannel_joint P j]
  apply ProbDist.ext_pmf
  funext ⟨x, yj⟩
  dsimp only [ProbDist.map, independentObservationCoupling, jointOfChannel]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · let weight (l : Fin m) (u : Y l) : ℝ :=
      if h : l = j then
        if (h ▸ u) = yj then (sourceChannel P l x).pmf u else 0
      else (sourceChannel P l x).pmf u
    calc
      _ = ∑ y : (∀ l : Fin m, Y l), P.fst.pmf x * ∏ l, weight l (y l) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y j = yj
        · have hp : (x, y j) = (x, yj) := Prod.ext rfl hy
          rw [ite_eq_left hp]
          congr 1
          refine Finset.prod_congr rfl fun l _ => ?_
          by_cases hl : l = j
          · subst l; simp [weight, hy]
          · simp [weight, hl]
        · have hp : (x, y j) ≠ (x, yj) := fun h => hy (Prod.mk.inj h).2
          have hzero : (∏ l, weight l (y l)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [weight, hy])
          rw [ite_eq_right hp, hzero, mul_zero]
      _ = _ := by
        rw [← Finset.mul_sum, ← Fintype.prod_sum weight]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp [weight]
        · intro l _ hl
          simp [weight, hl, ProbDist.sum_one]
        · exact fun h => (h (Finset.mem_univ j)).elim
  · intro x' _ hx
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hx (Prod.mk.inj h).1)
  · exact fun hx => (hx (Finset.mem_univ x)).elim

lemma kSourceSupport_independentObservationCoupling {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ) :
    kSourceSupport (independentObservationCoupling P) w = kSourceSupport P w := by
  unfold kSourceSupport
  rw [kSourceRegion_eq_of_marginals (independentObservationCoupling P) P (independentObservationCoupling_fst P) (independentObservationCoupling_marg P)]

/-- Mixing with a uniform law makes every observation symbol strictly positive. -/
def smoothObservation {Y : Type*} [Fintype Y] [Nonempty Y] (P : ProbDist Y)
    (mix : ℝ) (hmix : 0 ≤ mix) (hmix1 : mix ≤ 1) : ProbDist Y where
  pmf y := (1 - mix) * P.pmf y + mix * (1 / (Fintype.card Y : ℝ))
  nonneg y := add_nonneg (mul_nonneg (sub_nonneg.mpr hmix1) (P.nonneg y))
    (mul_nonneg hmix (by positivity))
  sum_one := by
    have hunif := (ProbDist.uniform : ProbDist Y).sum_one
    change (∑ _ : Y, (1 : ℝ) / (Fintype.card Y : ℝ)) = 1 at hunif
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, hunif]
    ring

theorem smoothObservation_pos {Y : Type*} [Fintype Y] [Nonempty Y] (P : ProbDist Y)
    {mix : ℝ} (hmix : 0 < mix) (hmix1 : mix ≤ 1) (y : Y) :
    0 < (smoothObservation P mix hmix.le hmix1).pmf y := by
  apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hmix1) (P.nonneg y))
  exact mul_pos hmix (by positivity)

/-- Replacing the input distribution and smoothing three independent observation channels
    changes the joint law by at most the input variation plus the three mixing weights. -/
theorem independentObservation_smooth_tv {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    (PX QX : ProbDist X) (W : ∀ j, Channel X (Y j)) {mix : ℝ} (hmix : 0 ≤ mix) (hmix1 : mix ≤ 1) :
    let W' : ∀ j, Channel X (Y j) := fun j x => smoothObservation (W j x) mix hmix hmix1
    tvDistance (jointOfChannel PX (independentObservation W))
      (jointOfChannel QX (independentObservation W')) ≤ tvDistance PX QX + 3 * mix := by
  intro W'
  let c := (1 - mix) ^ (3 : ℕ)
  have hc0 : 0 ≤ c := pow_nonneg (sub_nonneg.mpr hmix1) _
  have hc1 : c ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hmix1) (by linarith)
  have hcClose : 1 - c ≤ 3 * mix := by
    dsimp only [c]
    nlinarith [mul_nonneg (sq_nonneg mix) (show 0 ≤ 3 - mix by linarith)]
  let P := jointOfChannel PX (independentObservation W)
  let Q := jointOfChannel QX (independentObservation W')
  have hW (x : X) (y : ∀ j, Y j) :
      c * (independentObservation W x).pmf y ≤ (independentObservation W' x).pmf y := by
    have hprod : ∏ j : Fin 3, (1 - mix) * (W j x).pmf (y j) ≤ ∏ j : Fin 3, (W' j x).pmf (y j) := by
      refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (sub_nonneg.mpr hmix1) ((W j x).nonneg _)) ?_
      intro j _
      exact le_add_of_nonneg_right (mul_nonneg hmix (by positivity))
    simpa only [independentObservation, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, c] using hprod
  have hpoint (x : X) (y : ∀ j, Y j) :
      c * min (PX.pmf x) (QX.pmf x) * (independentObservation W x).pmf y ≤
        min (P.pmf (x, y)) (Q.pmf (x, y)) := by
    change _ ≤ min (PX.pmf x * (independentObservation W x).pmf y)
        (QX.pmf x * (independentObservation W' x).pmf y)
    have hnn := (independentObservation W x).nonneg y
    have hm0 : 0 ≤ min (PX.pmf x) (QX.pmf x) := le_min (PX.nonneg x) (QX.nonneg x)
    apply le_min
    · have hscale : c * min (PX.pmf x) (QX.pmf x) ≤ min (PX.pmf x) (QX.pmf x) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hm0
      exact mul_le_mul_of_nonneg_right (hscale.trans (min_le_left _ _)) hnn
    · calc _ = min (PX.pmf x) (QX.pmf x) * (c * (independentObservation W x).pmf y) := by ring
        _ ≤ min (PX.pmf x) (QX.pmf x) * (independentObservation W' x).pmf y :=
          mul_le_mul_of_nonneg_left (hW x y) hm0
        _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) ((independentObservation W' x).nonneg y)
  have hsum : c * (∑ x, min (PX.pmf x) (QX.pmf x)) ≤ ∑ xy, min (P.pmf xy) (Q.pmf xy) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc c * min (PX.pmf x) (QX.pmf x)
        = ∑ y, c * min (PX.pmf x) (QX.pmf x) * (independentObservation W x).pmf y := by
          rw [← Finset.mul_sum, (independentObservation W x).sum_one, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun y _ => hpoint x y
  change tvDistance P Q ≤ _
  rw [tvDistance_eq_one_sub_sum_min P Q, tvDistance_eq_one_sub_sum_min PX QX]
  have hbase : 0 ≤ 1 - ∑ x, min (PX.pmf x) (QX.pmf x) := by
    rw [← tvDistance_eq_one_sub_sum_min]
    exact tvDistance_nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_right hc1 hbase]

open Lean in
run_cmd do
  for decl in [``channelInputRefinement_support, ``kSourceSupport_independentObservationCoupling,
      ``smoothObservation_pos, ``independentObservation_smooth_tv] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
