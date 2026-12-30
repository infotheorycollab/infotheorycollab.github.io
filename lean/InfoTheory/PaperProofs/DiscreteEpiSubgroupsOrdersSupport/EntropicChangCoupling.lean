import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.EntropicChang
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.SubgroupTransfer

/-!
# KL identity for the sharpness coupling in the entropic Chang bound
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

/-- The mutual information of a finitely supported variable and a deterministic
function of it equals the entropy of the latter. -/
theorem klDivGroup_deterministic_graph {α β : Type*} (P : GroupPMF α) (g : α → β)
    (F : Finset α) (hF : ∀ u ∉ F, P.pmf u = 0) :
    klDivGroup (P.map (fun u => (u, g u))) (P.prod (P.map g)) = (P.map g).entropy := by
  classical
  let e (u : α) := (u, g u)
  let Z := P.map g
  let J := P.map e
  let S := F.image g
  let T := F.image e
  have hJ (u : α) (z : β) : J.pmf (u, z) = if g u = z then P.pmf u else 0 := by
    unfold J GroupPMF.map e
    dsimp only
    rw [tsum_eq_single u]
    · simp
    · intro x hx
      exact ite_eq_right (fun he => hx (congrArg Prod.fst he))
  have hJ₀ (p : α × β) (hp : p ∉ T) : J.pmf p = 0 := by
    obtain ⟨u, z⟩ := p
    rw [hJ]
    split_ifs with h
    · subst z
      exact hF u (fun hu => hp (Finset.mem_image_of_mem _ hu))
    · rfl
  have hZ (z : β) : Z.pmf z = ∑ u ∈ F.filter (fun u => g u = z), P.pmf u := by
    change (∑' u : α, if g u = z then P.pmf u else 0) = _
    rw [tsum_eq_sum (s := F) (fun u hu => by simp [hF u hu]), Finset.sum_filter]
  have hZ₀ (z : β) (hz : z ∉ S) : Z.pmf z = 0 := by
    rw [hZ]
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨huF, rfl⟩ := Finset.mem_filter.mp hu
    exact (hz (Finset.mem_image_of_mem _ huF)).elim
  have hinj : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  change klDivGroup J (P.prod Z) = Z.entropy
  rw [klDivGroup, tsum_eq_sum (s := T) (fun p hp => by rw [hJ₀ p hp, ite_eq_left rfl]),
    show T = F.image e from rfl, Finset.sum_image hinj.injOn, Z.entropy_eq_finset_sum hZ₀]
  have he (u : α) : (if J.pmf (e u) = 0 then 0 else
      J.pmf (e u) * Real.log (J.pmf (e u) / (P.prod Z).pmf (e u))) =
      -P.pmf u * Real.log (Z.pmf (g u)) := by
    change (if J.pmf (u, g u) = 0 then 0 else
      J.pmf (u, g u) * Real.log (J.pmf (u, g u) / (P.pmf u * Z.pmf (g u)))) = _
    simp only [hJ, eq_self, ite_true]
    by_cases hp : P.pmf u = 0
    · simp [hp]
    · have hu : u ∈ F := by
        by_contra hu
        exact hp (hF u hu)
      have hZu : 0 < Z.pmf (g u) := by
        rw [hZ]
        exact (lt_of_le_of_ne (P.nonneg u) (Ne.symm hp)).trans_le
          (Finset.single_le_sum (fun v _ => P.nonneg v) (Finset.mem_filter.mpr ⟨hu, rfl⟩))
      rw [ite_eq_right hp, div_mul_eq_div_div, div_self hp,
        Real.log_div one_ne_zero hZu.ne', Real.log_one, zero_sub, mul_neg, neg_mul]
  simp_rw [he]
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := S) (g := g)
    (fun u hu => Finset.mem_image_of_mem _ hu)]
  apply Finset.sum_congr rfl
  intro z _
  have hterms : (∑ u ∈ F.filter (fun u => g u = z), -P.pmf u * Real.log (Z.pmf (g u))) =
      ∑ u ∈ F.filter (fun u => g u = z), -P.pmf u * Real.log (Z.pmf z) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [(Finset.mem_filter.mp hu).2]
  rw [hterms, ← Finset.sum_mul, Finset.sum_neg_distrib, ← hZ, entTerm_eq_negMulLog (Z.nonneg z)]
  rfl

/-- Distinct frequencies of the rational grid are separated on the torus. -/
theorem torusNorm_grid_separation {m i j : ℕ} (hij : i < j) (hj : j < m) :
    1 / (m : ℝ) ≤ torusNorm ((j : ℝ) / m - (i : ℝ) / m) := by
  let x := (j : ℝ) / m - (i : ℝ) / m
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj
  have hi₀ : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hx : x = ((j : ℝ) - (i : ℝ)) / m := (sub_div _ _ _).symm
  have hlo : 1 / (m : ℝ) ≤ x := by
    rw [hx]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  have hhi : x ≤ 1 - 1 / (m : ℝ) := by
    calc
      x = ((j : ℝ) - (i : ℝ)) / m := hx
      _ ≤ ((m : ℝ) - 1) / m := div_le_div_of_nonneg_right (by linarith) hm.le
      _ = 1 - 1 / (m : ℝ) := by rw [sub_div, div_self hm.ne']
  have hx₀ : 0 < x := (one_div_pos.mpr hm).trans_le hlo
  have hx₁ : x < 1 := by linarith [one_div_pos.mpr hm]
  have hnear : |x - (round x : ℝ)| ≤ 1 / 2 := torusNorm_le_half x
  have hround₀ : (-1 : ℤ) < round x := by
    exact_mod_cast (show (-1 : ℝ) < (round x : ℝ) by linarith [(abs_le.mp hnear).2])
  have hround₁ : round x < (2 : ℤ) := by
    exact_mod_cast (show (round x : ℝ) < (2 : ℝ) by linarith [(abs_le.mp hnear).1])
  change 1 / (m : ℝ) ≤ |x - (round x : ℝ)|
  have hcases : round x = 0 ∨ round x = 1 := by omega
  rcases hcases with h | h
  · rw [h, Int.cast_zero, sub_zero, abs_of_nonneg hx₀.le]
    exact hlo
  · rw [h, Int.cast_one, abs_of_nonpos (by linarith)]
    linarith

/-- The deterministic sharpness coupling has the stated KL divergence and the
frequency grid is separated both at its spacing and at the reciprocal side length. -/
theorem entropic_chang_sharpness_with_kl {B a : ℝ} (hB : 1 ≤ B) (ha₀ : 0 < a)
    (ha₁ : a ≤ 1 / 4) :
    let m := Nat.floor (Real.exp ((B - Real.log 2) / a))
    let L := m * Nat.ceil (2 / a)
    ∃ (_hm : 3 ≤ m) (hL : 0 < L) (Z : ℤ → ℤ),
      let U := unifRangePMF L hL
      klDivGroup (U.map (fun u => (u, Z u))) (U.prod (U.map Z)) = (U.map Z).entropy ∧
      (U.map Z).entropy ≤ B ∧
      (∀ j : ℕ, j < m → a / 2 ≤ ‖charFn (U.map (fun u => u + Z u)) ((j : ℝ) / (m : ℝ))‖) ∧
      ∀ i j : ℕ, i < j → j < m →
        1 / (m : ℝ) ≤ torusNorm ((j : ℝ) / m - (i : ℝ) / m) ∧
        1 / (L : ℝ) ≤ torusNorm ((j : ℝ) / m - (i : ℝ) / m) := by
  intro m L
  obtain ⟨hm, hL, Z, hEnt, hFourier⟩ := entropic_chang_sharpness hB ha₀ ha₁
  refine ⟨hm, hL, Z, ?_, hEnt, hFourier, ?_⟩
  · apply klDivGroup_deterministic_graph _ _ (Finset.Ico (0 : ℤ) (L : ℤ))
    intro u hu
    unfold unifRangePMF
    dsimp only
    exact ite_eq_right (fun h => hu (Finset.mem_Ico.mpr h))
  · intro i j hij hj
    have hmL : m ≤ L := Nat.le_mul_of_pos_right m (Nat.ceil_pos.mpr (by positivity))
    have hspacing : 1 / (L : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmL)
    have hgrid := torusNorm_grid_separation hij hj
    exact ⟨hgrid, hspacing.trans hgrid⟩

run_cmd do
  for result in #[``klDivGroup_deterministic_graph, ``torusNorm_grid_separation, ``entropic_chang_sharpness_with_kl] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
