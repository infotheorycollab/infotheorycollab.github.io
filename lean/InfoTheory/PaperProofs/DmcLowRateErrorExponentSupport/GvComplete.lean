import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.DistanceUpper
import InfoTheory.Known.Channels

/-! The GV equivalence after instantiating the paper's internal distance and boundedness steps. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Set
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
open scoped BigOperators

/-- The straight-line gap bound with the prefix-list and Gallager results as the
published coding inputs. -/
theorem same_branch_gap_bound {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) (hGal : GallagerAchievabilityInput W)
    (hList : PrefixListConverseInput W) {R : ℝ} (hR₀ : 0 < R) (hRC : R < W.capacity) :
    let z := bhatt W
    let b := bParam z
    let sW := sWParam z
    let Rc := tWStar W
    (LW W R ≤ E_minus W R ∧ LW W R ≤ E_plus W R) ∧
    (R ≤ sW → E_minus W R - LW W R ≤ b * Delta_minus R ∧ E_plus W R - LW W R ≤ b * Delta_plus R) ∧
    (sW ≤ R → R ≤ Rc →
      E_minus W R - LW W R ≤ b * ((Rc - R) / (Rc - sW)) * Delta_minus sW ∧
      E_plus W R - LW W R ≤ b * ((Rc - R) / (Rc - sW)) * Delta_plus sW) ∧
    (Rc ≤ R → E_minus W R = LW W R ∧ E_plus W R = LW W R) := by
  obtain ⟨hsW, hsc⟩ := thm3_sW_lt_Rcrit W hW
  have hc := hsc.trans (thm3_critical_rate_ordering W hW hGal).1
  exact thm3_same_branch_gap_bound W hW hGal hList (distSandwichUpper_of_overlap W hW)
    (E_minus_admissible_bdd W hList hsW hc) (E_plus_admissible_bdd W hList hsW hc) hR₀ hRC

/-- GV tightness in either limit convention implies reliability exactness on the
entire distinct-overlapping binary-input class. -/
theorem gv_tightness_implies_reliability {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) (hGal : GallagerAchievabilityInput W)
    (hList : PrefixListConverseInput W) :
    ((∀ R, 0 < R → R < 1 → delta_minus R = dGV R) →
      ∀ R, 0 < R → R < W.capacity → E_minus W R = LW W R) ∧
    ((∀ R, 0 < R → R < 1 → delta_plus R = dGV R) →
      ∀ R, 0 < R → R < W.capacity → E_plus W R = LW W R) := by
  obtain ⟨hsW, hsc⟩ := thm3_sW_lt_Rcrit W hW
  have hc := hsc.trans (thm3_critical_rate_ordering W hW hGal).1
  exact thm3_gv_implies_dmc W hW hGal hList (distSandwichUpper_of_overlap W hW)
    (E_minus_admissible_bdd W hList hsW hc) (E_plus_admissible_bdd W hList hsW hc)

/-- All BSCs with crossover below one half satisfy the capacity formula needed for the reductions. -/
private lemma bsc_capacity_input (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    (bsc p hp₀.le (by linarith)).capacity = 1 - binaryEntropy p :=
  InfoTheory.Known.bsc_capacity hp₀.le (by linarith)

/-- BSC reliability exactness implies GV tightness, in either limit convention. -/
theorem bsc_reliability_implies_gv
    (hList : ∀ (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2),
      PrefixListConverseInput (bsc p hp₀.le (by linarith))) :
    ((∀ (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (R : ℝ), 0 < R →
        R < 1 - binaryEntropy p → E_minus (bsc p hp₀.le (by linarith)) R =
          LW (bsc p hp₀.le (by linarith)) R) →
      ∀ R, 0 < R → R < 1 → delta_minus R = dGV R) ∧
    ((∀ (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (R : ℝ), 0 < R →
        R < 1 - binaryEntropy p → E_plus (bsc p hp₀.le (by linarith)) R =
          LW (bsc p hp₀.le (by linarith)) R) →
      ∀ R, 0 < R → R < 1 → delta_plus R = dGV R) := by
  constructor
  · intro hB R hR₀ hR₁
    refine le_antisymm (thm3_bsc_implies_gv_le bsc_capacity_input ?_ ?_ hB R hR₀ hR₁)
      (gv_le_both_distances hR₀ hR₁).1
    · intro p hp₀ hp₁ R hR hRC
      exact E_minus_admissible_bdd _ (hList p hp₀ hp₁) hR
        (by rw [bsc_capacity_input p hp₀ hp₁]; exact hRC)
    · intro p hp₀ hp₁ R hR hRC
      exact E_plus_admissible_bdd _ (hList p hp₀ hp₁) hR
        (by rw [bsc_capacity_input p hp₀ hp₁]; exact hRC)
  · intro hB R hR₀ hR₁
    have hgv := gv_le_both_distances hR₀ hR₁
    refine le_antisymm (thm3_bsc_implies_gv_plus_le bsc_capacity_input ?_ ?_ hB R hR₀ hR₁)
      (hgv.1.trans hgv.2)
    · intro p hp₀ hp₁ R hR hRC
      exact E_minus_admissible_bdd _ (hList p hp₀ hp₁) hR
        (by rw [bsc_capacity_input p hp₀ hp₁]; exact hRC)
    · intro p hp₀ hp₁ R hR hRC
      exact E_plus_admissible_bdd _ (hList p hp₀ hp₁) hR
        (by rw [bsc_capacity_input p hp₀ hp₁]; exact hRC)

/-- Strictly positive distinct binary rows have Bhattacharyya coefficient in `(0,1)`. -/
theorem distinctOverlapping_of_positive {β : Type*} [Fintype β] (W : DMC Bool β)
    (hpos : ∀ x y, 0 < W.trans x y)
    (hdistinct : ∃ y : β, W.trans false y ≠ W.trans true y) :
    DistinctOverlapping W := by
  obtain ⟨y, hy⟩ := hdistinct
  have hpositive : 0 < bhatt W := by
    unfold bhatt
    exact (Real.sqrt_pos.2 (mul_pos (hpos true y) (hpos false y))).trans_le
      (Finset.single_le_sum (fun z _ => Real.sqrt_nonneg (W.trans true z * W.trans false z))
        (Finset.mem_univ y))
  have hsq (z : β) : (Real.sqrt (W.trans false z) - Real.sqrt (W.trans true z)) ^ 2 =
      W.trans false z + W.trans true z - 2 * Real.sqrt (W.trans true z * W.trans false z) := by
    rw [Real.sqrt_mul (W.nonneg true z)]
    nlinarith only [Real.sq_sqrt (W.nonneg false z), Real.sq_sqrt (W.nonneg true z)]
  have hdiff : Real.sqrt (W.trans false y) - Real.sqrt (W.trans true y) ≠ 0 := by
    intro h
    have hz := congrArg (fun x : ℝ => x ^ 2) (sub_eq_zero.mp h)
    exact hy (by simpa only [Real.sq_sqrt (W.nonneg false y), Real.sq_sqrt (W.nonneg true y)] using hz)
  have hsum : 0 < ∑ z : β, (Real.sqrt (W.trans false z) - Real.sqrt (W.trans true z)) ^ 2 :=
    (sq_pos_of_ne_zero hdiff).trans_le
      (Finset.single_le_sum
        (fun z (_ : z ∈ Finset.univ) => sq_nonneg (Real.sqrt (W.trans false z) -
          Real.sqrt (W.trans true z))) (Finset.mem_univ y))
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, W.sum_one, ← Finset.mul_sum] at hsum
  exact ⟨hpositive, by unfold bhatt; linarith⟩

/-- Under the manuscript's strict-positivity and distinctness assumptions, GV tightness
implies exact reliability in the selected limit convention. -/
theorem gv_tightness_implies_positive_reliability {β : Type*} [Fintype β] [DecidableEq β]
    (W : DMC Bool β) (hpos : ∀ x y, 0 < W.trans x y)
    (hdistinct : ∃ y : β, W.trans false y ≠ W.trans true y)
    (hGal : GallagerAchievabilityInput W) (hList : PrefixListConverseInput W) :
    ((∀ R, 0 < R → R < 1 → delta_minus R = dGV R) →
      ∀ R, 0 < R → R < W.capacity → E_minus W R = LW W R) ∧
    ((∀ R, 0 < R → R < 1 → delta_plus R = dGV R) →
      ∀ R, 0 < R → R < W.capacity → E_plus W R = LW W R) :=
  gv_tightness_implies_reliability W (distinctOverlapping_of_positive W hpos hdistinct) hGal hList

private def positiveBinaryReliabilityExact
    (E : ∀ {β : Type} [Fintype β] [DecidableEq β], DMC Bool β → ℝ → ℝ) : Prop :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] (W : DMC Bool β),
    (∀ x y, 0 < W.trans x y) → (∃ y, W.trans false y ≠ W.trans true y) →
    ∀ R, 0 < R → R < W.capacity → E W R = LW W R

private def bscReliabilityExact (E : DMC Bool Bool → ℝ → ℝ) : Prop :=
  ∀ (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) (R : ℝ), 0 < R → R < 1 - binaryEntropy p →
    E (bsc p hp₀.le (by linarith)) R = LW (bsc p hp₀.le (by linarith)) R

private lemma bsc_positive_distinct (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2) :
    let W := bsc p hp₀.le (by linarith)
    (∀ x y, 0 < W.trans x y) ∧ (∃ y, W.trans false y ≠ W.trans true y) := by
  intro W
  constructor
  · intro x y
    by_cases hxy : x = y
    · simpa [W, bsc, hxy] using (show 0 < 1 - p by linarith)
    · simpa [W, bsc, hxy] using hp₀
  · refine ⟨false, ?_⟩
    simp [W, bsc]
    linarith

private lemma bsc_reliability_of_positive_binary
    (E : ∀ {β : Type} [Fintype β] [DecidableEq β], DMC Bool β → ℝ → ℝ)
    (h : positiveBinaryReliabilityExact E) : bscReliabilityExact (fun W R => E W R) := by
  intro p hp₀ hp₁ R hR hRC
  let W := bsc p hp₀.le (by linarith)
  obtain ⟨hpos, hdistinct⟩ := bsc_positive_distinct p hp₀ hp₁
  exact h W hpos hdistinct R hR (by rw [bsc_capacity_input p hp₀ hp₁]; exact hRC)

/-- Theorem 3(3), all three equivalent claims in each limit convention. -/
theorem gv_reliability_equivalence
    (hGal : ∀ {β : Type} [Fintype β] [DecidableEq β] (W : DMC Bool β),
      DistinctOverlapping W → GallagerAchievabilityInput W)
    (hList : ∀ {β : Type} [Fintype β] [DecidableEq β] (W : DMC Bool β),
      DistinctOverlapping W → PrefixListConverseInput W) :
    let gm := ∀ R, 0 < R → R < 1 → delta_minus R = dGV R
    let gp := ∀ R, 0 < R → R < 1 → delta_plus R = dGV R
    let am := positiveBinaryReliabilityExact (fun W R => E_minus W R)
    let ap := positiveBinaryReliabilityExact (fun W R => E_plus W R)
    let bm := bscReliabilityExact E_minus
    let bp := bscReliabilityExact E_plus
    ((am ↔ bm) ∧ (bm ↔ gm)) ∧ ((ap ↔ bp) ∧ (bp ↔ gp)) := by
  intro gm gp am ap bm bp
  have habm : am → bm := bsc_reliability_of_positive_binary _
  have habp : ap → bp := bsc_reliability_of_positive_binary _
  obtain ⟨hbgm, hbgp⟩ := bsc_reliability_implies_gv (fun p hp₀ hp₁ => by
    let W := bsc p hp₀.le (by linarith)
    obtain ⟨hpos, hdistinct⟩ := bsc_positive_distinct p hp₀ hp₁
    exact hList W (distinctOverlapping_of_positive W hpos hdistinct))
  have hgam : gm → am := by
    intro hg β _ _ W hpos hdistinct
    have hW := distinctOverlapping_of_positive W hpos hdistinct
    exact (gv_tightness_implies_reliability W hW (hGal W hW) (hList W hW)).1 hg
  have hgap : gp → ap := by
    intro hg β _ _ W hpos hdistinct
    have hW := distinctOverlapping_of_positive W hpos hdistinct
    exact (gv_tightness_implies_reliability W hW (hGal W hW) (hList W hW)).2 hg
  exact ⟨⟨⟨habm, fun hb => hgam (hbgm hb)⟩, ⟨hbgm, fun hg => habm (hgam hg)⟩⟩,
    ⟨⟨habp, fun hb => hgap (hbgp hb)⟩, ⟨hbgp, fun hg => habp (hgap hg)⟩⟩⟩

run_cmd do
  for result in #[``same_branch_gap_bound, ``gv_tightness_implies_reliability,
    ``bsc_reliability_implies_gv, ``distinctOverlapping_of_positive,
    ``gv_tightness_implies_positive_reliability, ``gv_reliability_equivalence] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
