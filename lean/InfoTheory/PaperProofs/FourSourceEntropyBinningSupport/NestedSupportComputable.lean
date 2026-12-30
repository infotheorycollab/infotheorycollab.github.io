import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BlockSupportApprox
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.NestedParameterGrid
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2b

/-! Uniform rational support approximation when a bounded nested chain attains the support. -/

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

section

variable {m B : ℕ} {X : Type} {Y : Fin 3 → Type}
variable [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

local notation "Ω" => NestedParameterJoint (X := X) (Y := Y) m B
local notation "Param" => NestedParameter (X := X) (Y := Y) m B
local notation "RatParam" => NestedRationalParameter X Y m B

/-- Search the finite rational bracket at increasing precision and take its midpoint. -/
def boundedNestedSupportAt (p : X × (∀ j : Fin 3, Y j) → ℚ)
    (w : Fin 4 → ℚ) (ε : ℚ)
    (hn : ∀ n, ((nestedOuterGrid (m := m) (B := B) p w).relaxed n).Nonempty)
    (hclose : ∃ n,
      (nestedOuterGrid (m := m) (B := B) p w).upper n (hn n) - rationalBlockLower p w n ≤ 2 * ε) : ℚ :=
  rationalBracketAt (rationalBlockLower p w) (fun n => (nestedOuterGrid p w).upper n (hn n)) ε hclose

set_option maxHeartbeats 1600000 in
theorem nestedOuterGrid_support_bounds
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) {p : X × (∀ j : Fin 3, Y j) → ℚ}
    (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (w : Fin 4 → ℚ) (hB : 1 ≤ B)
    (hatt : ∃ v ∈ RmBounded P m B, dot (fun i => (w i : ℝ)) v = kSourceSupport P (fun i => (w i : ℝ))) :
    let G : RationalOuterGrid RatParam := nestedOuterGrid p w
    let s := kSourceSupport P (fun i => (w i : ℝ))
    ∃ hn : ∀ n, (G.relaxed n).Nonempty,
      (∀ n, s ≤ (G.upper n (hn n) : ℝ)) ∧
      Tendsto (fun n => (G.upper n (hn n) : ℝ)) atTop (𝓝 s) := by
  let G : RationalOuterGrid RatParam := nestedOuterGrid p w
  let W : Fin 4 → ℝ := fun i => (w i : ℝ)
  let s := kSourceSupport P W
  let K : Set Param := nestedParameterDomain (nestedCostCap X m : ℝ)
  let F : Param → ℝ := fun x => dot W (nestedParameterTuple m B x)
  let V : Param → ℝ := nestedParameterViolation P
  have hImage : RmBounded P m B =
      nestedParameterTuple m B '' nestedParameterFeasible P m B (nestedCostCap X m : ℝ) :=
    RmBounded_eq_nestedParameterImage P m B _ hB (sourceHX_mul_le_nestedCostCap P m)
  obtain ⟨v, hv, hdot⟩ := hatt
  rw [hImage] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  have hx' : x ∈ K ∧ V x ≤ 0 := (nestedParameterFeasible_iff P _).mp hx
  have hCover (n : ℕ) :
      ∃ y ∈ G.points n, |F (liftNestedRationalParameter y) - F x| ≤ (G.error n : ℝ) ∧
        |V (liftNestedRationalParameter y) - V x| ≤ (G.error n : ℝ) :=
    nestedOuterGrid_cover (m := m) (B := B) P p w n hx'.1
  have hEval (n : ℕ) (y : RatParam) (hy : y ∈ G.points n) :
      |(G.score n y : ℝ) - F (liftNestedRationalParameter y)| ≤ (G.error n : ℝ) ∧
        |(G.violation n y : ℝ) - V (liftNestedRationalParameter y)| ≤ (G.error n : ℝ) :=
    nestedOuterGrid_eval (m := m) (B := B) P hp w n hy
  have hn (n : ℕ) : (G.relaxed n).Nonempty := by
    obtain ⟨y, hy, _⟩ := G.admits_near_maximizer liftNestedRationalParameter F V n hx'.2
      (hCover n) (hEval n)
    exact ⟨y, hy⟩
  have hVal : F x = s := hdot
  have hs (n : ℕ) : s ≤ (G.upper n (hn n) : ℝ) :=
    (le_of_eq hVal.symm).trans
      (G.upper_sound liftNestedRationalParameter F V n hx'.2 (hCover n) (hEval n) (hn n))
  have hContinuous : Continuous F := by
    unfold F dot
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (nestedParameterTuple_continuous m B))
  have hMax (z : Param) (hz : z ∈ K) (hz' : V z ≤ 0) : F z ≤ s := by
    have hzFeasible := (nestedParameterFeasible_iff P _).mpr ⟨hz, hz'⟩
    have hzB : nestedParameterTuple m B z ∈ RmBounded P m B := by
      rw [hImage]
      exact ⟨z, hzFeasible, rfl⟩
    have hzR : nestedParameterTuple m B z ∈ kSourceRegion P := by
      obtain ⟨C, c, _, hf, hEq⟩ := hzB
      exact Rm_subset_kSourceRegion P m ⟨C, c, hf, hEq⟩
    exact dot_le_kSourceSupport P W hzR
  have hLift (n : ℕ) (y : RatParam) (hy : y ∈ G.points n) :
      liftNestedRationalParameter y ∈ K :=
    nestedGridPoints_valid (m := m) (B := B) hy
  have hError : Tendsto (fun n => (G.error n : ℝ)) atTop (𝓝 0) :=
    nestedOuterGrid_error_tendsto (m := m) (B := B) p w
  exact ⟨hn, hs, G.upper_tendsto liftNestedRationalParameter (K := K) (F := F) (V := V)
    (nestedParameterDomain_isCompact _) hContinuous (nestedParameterViolation_continuous P)
    hMax hLift hEval hError hn hs⟩

/-- Every bounded nested-chain attainment theorem supplies an executable support approximation. -/
theorem boundedNestedSupportAt_error
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) {p : X × (∀ j : Fin 3, Y j) → ℚ}
    (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (w : Fin 4 → ℚ) (hB : 1 ≤ B)
    (hatt : ∃ v ∈ RmBounded P m B, dot (fun i => (w i : ℝ)) v = kSourceSupport P (fun i => (w i : ℝ)))
    (ε : ℚ) (hε : 0 < ε) :
    ∃ (hn : ∀ n, ((nestedOuterGrid (m := m) (B := B) p w).relaxed n).Nonempty)
      (hclose : ∃ n,
        (nestedOuterGrid (m := m) (B := B) p w).upper n (hn n) - rationalBlockLower p w n ≤ 2 * ε),
      |(boundedNestedSupportAt p w ε hn hclose : ℝ) -
        kSourceSupport P (fun i => (w i : ℝ))| ≤ (ε : ℝ) := by
  obtain ⟨hn, hhi, hlimit⟩ := nestedOuterGrid_support_bounds P hp w hB hatt
  let lower := rationalBlockLower p w
  let upper := fun n => (nestedOuterGrid p w).upper n (hn n)
  let s := kSourceSupport P (fun i => (w i : ℝ))
  have hlo (n : ℕ) : (lower n : ℝ) ≤ s := rationalBlockLower_le P hp w n
  have hLower := rationalBlockLower_tendsto P hp w
  have hdiff : Tendsto (fun n => (upper n : ℝ) - (lower n : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_self] using hlimit.sub hLower
  have hsmall : 0 < 2 * (ε : ℝ) := by positivity
  obtain ⟨n, hnClose⟩ := ((tendsto_order.mp hdiff).2 _ hsmall).exists
  have hClose : ∃ n, upper n - lower n ≤ 2 * ε := by
    exact ⟨n, by exact_mod_cast hnClose.le⟩
  exact ⟨hn, hClose, rationalBracketAt_error lower upper ε hClose hlo hhi⟩

theorem boundedNested_attains_of_region_eq (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (w : Fin 4 → ℝ) (hB : 1 ≤ B) (hEq : kSourceRegion P = convexHull ℝ (RmBounded P m B)) :
    ∃ v ∈ RmBounded P m B, dot w v = kSourceSupport P w := by
  have hNE : (RmBounded P m B).Nonempty := by
    by_contra h
    have hEmpty := Set.not_nonempty_iff_eq_empty.mp h
    rw [hEmpty, convexHull_empty] at hEq
    simpa [hEq] using kSourceRegion_nonempty P
  have hCont : Continuous (dot w) := by
    unfold dot
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨v, hv, hMax⟩ := (RmBounded_isCompact P m B hB).exists_isMaxOn hNE hCont.continuousOn
  let K : Set (Fin 4 → ℝ) := {u | dot w u ≤ dot w v}
  have hK : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change dot w (a • x + b • y) ≤ dot w v
    have hLin : dot w (a • x + b • y) = a * dot w x + b * dot w y := by
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hLin]
    calc _ ≤ a * dot w v + b * dot w v := add_le_add
          (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have hle : kSourceSupport P w ≤ dot w v := by
    rw [kSourceSupport_le_iff, hEq]
    exact convexHull_min (fun u hu => isMaxOn_iff.mp hMax u hu) hK
  have hvR : v ∈ kSourceRegion P := by
    rw [hEq]
    exact subset_convexHull ℝ _ hv
  exact ⟨v, hv, le_antisymm (dot_le_kSourceSupport P w hvR) hle⟩

/-- Every tolerance supplies a rational answer from the same finite-search procedure. -/
def BoundedNestedSupportComputable
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (p : X × (∀ j : Fin 3, Y j) → ℚ)
    (w : Fin 4 → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε →
    ∃ (hn : ∀ n, ((nestedOuterGrid (m := m) (B := B) p w).relaxed n).Nonempty)
      (hclose : ∃ n,
        (nestedOuterGrid (m := m) (B := B) p w).upper n (hn n) - rationalBlockLower p w n ≤ 2 * ε),
      |(boundedNestedSupportAt p w ε hn hclose : ℝ) -
        kSourceSupport P (fun i => (w i : ℝ))| ≤ (ε : ℝ)


end

open Lean in
run_cmd do
  for result in #[``nestedOuterGrid_support_bounds, ``boundedNestedSupportAt_error, ``boundedNested_attains_of_region_eq] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
