import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Spans
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.TwCount
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.BlockBounds
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Regime
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! Theorem (treewidth threshold), part 1: `R(T_w) ≤ S(T_w) = o(1)` below `b - log₂ b - ω(1)`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset Filter Real
open scoped Topology

variable {n : ℕ}

open Classical in
/-- The edge sets of treewidth at most `w`. -/
noncomputable def twFamily (n w : ℕ) : Finset (Finset (Edge n)) :=
  (univ : Finset (Finset (Edge n))).filter fun E => twAtMost E w

/-- The treewidth subspace `T_w = span{χ_E : tw(E) ≤ w}`. -/
noncomputable def twSpan (n w : ℕ) : Submodule ℝ (GraphSample n → ℝ) := walshSpan (twFamily n w)

theorem two_le_card_incident {E : Finset (Edge n)} (hE : E ≠ ∅) : 2 ≤ (incidentVertices E).card := by
  obtain ⟨⟨z, hz⟩, he⟩ := nonempty_iff_ne_empty.2 hE
  induction z using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := fun h => hz (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    exact Finset.one_lt_card.2 ⟨x, mem_incidentVertices.2 ⟨_, he, Sym2.mem_mk_left x y⟩,
      y, mem_incidentVertices.2 ⟨_, he, Sym2.mem_mk_right x y⟩, hxy⟩

open Classical in
/-- The chi-square mass of `T_w` is at most `∑_{v ≥ 2} N(v,w) C(k,v)²/C(n,v)`. -/
theorem twMass_le_count {k : ℕ} (hk : k ≤ n) (w : ℕ) :
    walshMass (plantedGraphLaw n k hk) (twFamily n w) ≤
      ∑ v ∈ range (n + 1), if 2 ≤ v then
        (labelledTwCount v w : ℝ) * ((k.choose v : ℝ)^2 / n.choose v) else 0 := by
  set S := (twFamily n w).erase ∅
  let g : Finset (Fin n) → ℝ := fun U => ((k.choose U.card : ℝ) / n.choose U.card)^2
  have h1 : walshMass (plantedGraphLaw n k hk) (twFamily n w) = ∑ E ∈ S, g (incidentVertices E) := by
    unfold walshMass
    exact sum_congr rfl fun E _ => by rw [planted_walsh_mean]
  have h2 : ∑ E ∈ S, g (incidentVertices E) =
      ∑ U ∈ (univ : Finset (Finset (Fin n))), ∑ E ∈ S with incidentVertices E = U, g (incidentVertices E) :=
    (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
  have h3 : ∀ U : Finset (Fin n), ∑ E ∈ S with incidentVertices E = U, g (incidentVertices E) ≤
      if 2 ≤ U.card then (labelledTwCount U.card w : ℝ) * g U else 0 := by
    intro U
    have hc : ∑ E ∈ S with incidentVertices E = U, g (incidentVertices E) =
        (S.filter fun E => incidentVertices E = U).card * g U := by
      rw [sum_congr rfl fun E hE => by rw [(mem_filter.1 hE).2], sum_const, nsmul_eq_mul]
    rw [hc]
    split_ifs with h2U
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hsub : (S.filter fun E => incidentVertices E = U) ⊆
          (univ : Finset (Finset (Edge n))).filter (fun E => incidentVertices E = U ∧ twAtMost E w) := by
        intro E hE
        simp only [S, twFamily, mem_filter, mem_erase, mem_univ, true_and] at hE ⊢
        exact ⟨hE.2, hE.1.2⟩
      exact_mod_cast (card_le_card hsub).trans (card_support_tw_le U rfl w)
    · have : (S.filter fun E => incidentVertices E = U) = ∅ := by
        apply filter_eq_empty_iff.2
        intro E hE hEU
        have := two_le_card_incident (mem_erase.1 hE).1
        rw [hEU] at this
        exact h2U this
      simp [this]
  have h4 : ∑ U ∈ (univ : Finset (Finset (Fin n))),
      (if 2 ≤ U.card then (labelledTwCount U.card w : ℝ) * g U else 0) =
      ∑ v ∈ range (n + 1), (n.choose v) • (if 2 ≤ v then
        (labelledTwCount v w : ℝ) * ((k.choose v : ℝ) / n.choose v)^2 else 0) := by
    rw [← powerset_univ]
    have := sum_powerset_apply_card (fun v => if 2 ≤ v then
        (labelledTwCount v w : ℝ) * ((k.choose v : ℝ) / n.choose v)^2 else 0)
        (x := (univ : Finset (Fin n)))
    simpa [g, card_univ, Fintype.card_fin] using this
  rw [h1, h2]
  refine (sum_le_sum fun U _ => h3 U).trans (le_of_eq ?_)
  rw [h4]
  refine sum_congr rfl fun v hv => ?_
  have hvn : v ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hv)
  have hc : (n.choose v : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hvn).ne'
  split_ifs
  · rw [nsmul_eq_mul]; field_simp
  · simp

/-- Geometric tail: `∑_{2 ≤ v < N} r^v ≤ 8 r²` for `0 ≤ r ≤ 1/2`. -/
theorem geom_tail_le {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1/2) (N : ℕ) :
    ∑ v ∈ range N, (if 2 ≤ v then r ^ v else 0) ≤ 8 * r^2 := by
  have hterm : ∀ v, (if 2 ≤ v then r ^ v else 0) ≤ 4 * r^2 * (1/2:ℝ)^v := by
    intro v
    split_ifs with h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have : r ^ j ≤ (1/2:ℝ)^j := pow_le_pow_left₀ hr hr2 j
      rw [pow_add, pow_add]
      norm_num
      nlinarith [sq_nonneg r, pow_nonneg hr j]
    · positivity
  calc _ ≤ ∑ v ∈ range N, 4 * r^2 * (1/2:ℝ)^v := sum_le_sum fun v _ => hterm v
    _ = 4 * r^2 * ∑ v ∈ range N, (1/2:ℝ)^v := by rw [mul_sum]
    _ ≤ 4 * r^2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = 8 * r^2 := by ring

/-- Finite form: with `r = 4(w+1)2^w k²/n ≤ 1/2`, `R(T_w) ≤ S(T_w) ≤ 8 r²`. -/
theorem tw_lower_finite (hB : BasteNoySauBound) {k : ℕ} (hk : k ≤ n) (hn : 0 < n) (w : ℕ)
    (hr : 4 * (w + 1) * 2 ^ w * (k:ℝ)^2 / n ≤ 1/2) :
    subspaceRatio (plantedGraphLaw n k hk) (nullGraphLaw n) (twSpan n w) ≤
        chiSubspace (plantedGraphLaw n k hk) (nullGraphLaw n) (twSpan n w) ∧
      chiSubspace (plantedGraphLaw n k hk) (nullGraphLaw n) (twSpan n w) ≤
        8 * (4 * (w + 1) * 2 ^ w * (k:ℝ)^2 / n)^2 := by
  refine ⟨subspaceRatio_le_chiSubspace _ _, (chiSubspace_le_mass _ _).trans ?_⟩
  set r : ℝ := 4 * (w + 1) * 2 ^ w * (k:ℝ)^2 / n with hrdef
  have hr0 : 0 ≤ r := by positivity
  refine (twMass_le_count hk w).trans ((sum_le_sum fun v _ => ?_).trans (geom_tail_le hr0 hr (n+1)))
  split_ifs with h
  · have hN := tw_count hB v w
    have hc := choose_sq_div_le hk hn v
    have hfac : (0:ℝ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
    calc (labelledTwCount v w : ℝ) * ((k.choose v : ℝ)^2 / n.choose v)
        ≤ (v.factorial * (4 * (w + 1) * 2 ^ w) ^ v) * (((k:ℝ)^2 / n)^v / v.factorial) :=
          mul_le_mul hN hc (by positivity) (by positivity)
      _ = (4 * ((w:ℝ) + 1) * 2 ^ w) ^ v * (((k:ℝ)^2 / n)^v) := by
          field_simp
      _ = r ^ v := by
          rw [← mul_pow, hrdef]
          congr 1
          ring
  · exact le_rfl

/-- General form of the lower bound: if `4(w+1)2^w k²/n → 0` then `S(T_w) → 0`. -/
theorem tw_lower_tendsto (hB : BasteNoySauBound) (k w : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (hr : Tendsto (fun n => 4 * ((w n : ℝ) + 1) * 2 ^ (w n) * (k n : ℝ)^2 / n) atTop (𝓝 0)) :
    Tendsto (fun n => chiSubspace (plantedGraphLaw n (k n) (hk n)) (nullGraphLaw n)
      (twSpan n (w n))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => 8 * (4 * ((w n : ℝ) + 1) * 2 ^ (w n) * (k n : ℝ)^2 / n)^2)
      atTop (𝓝 0) := by simpa using (hr.pow 2).const_mul 8
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
  · exact Eventually.of_forall fun n => chiSubspace_nonneg _ _
  · filter_upwards [(tendsto_order.1 hr).2 (1/2) (by norm_num), eventually_ge_atTop 1] with n hn h1
    exact (tw_lower_finite hB (hk n) h1 (w n) hn.le).2

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
