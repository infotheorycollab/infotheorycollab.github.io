import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.HubCollision
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.TreewidthLower
import Mathlib.Data.Nat.Choose.Sum

/-! Moments of the hub-block statistic `F = ∑_{E ∈ 𝓗} χ_E` under the null and planted laws. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

variable {n : ℕ}

/-- Averaging over the clique location: `E_K g(|U ∩ K|) ≤ ∑_t C(v,t) g(t) C(k,t)/C(n,t)`. -/
theorem avg_inter_le {k : ℕ} (hk : k ≤ n) (U : Finset (Fin n)) (hUk : U.card ≤ k)
    (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t) :
    ∑ K : CliqueSet n k, (1 / (n.choose k : ℝ)) * g (U ∩ K.1).card ≤
      ∑ t ∈ range (U.card + 1), (U.card.choose t : ℝ) * (g t * ((k.choose t : ℝ) / n.choose t)) := by
  classical
  have h1 : ∀ K : CliqueSet n k, g (U ∩ K.1).card ≤
      ∑ T ∈ U.powerset, if T ⊆ K.1 then g T.card else 0 := by
    intro K
    have := single_le_sum (f := fun T => if T ⊆ K.1 then g T.card else 0)
      (fun T _ => by split_ifs; exact hg _; exact le_rfl) (mem_powerset.2 (inter_subset_left (s₁ := U) (s₂ := K.1)))
    simpa [inter_subset_right] using this
  have h2 : ∀ T ∈ U.powerset, ∑ K : CliqueSet n k, (1 / (n.choose k : ℝ)) *
      (if T ⊆ K.1 then g T.card else 0) = g T.card * ((k.choose T.card : ℝ) / n.choose T.card) := by
    intro T hT
    have hTk : T.card ≤ k := (card_le_card (mem_powerset.1 hT)).trans hUk
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (univ.filter fun K : CliqueSet n k => T ⊆ K.1).card = (n - T.card).choose (k - T.card) := by
      rw [← clique_subset_card T hTk, Fintype.card_subtype]
    rw [hc, ← choose_choose_ratio hk hTk]
    ring
  calc ∑ K : CliqueSet n k, (1 / (n.choose k : ℝ)) * g (U ∩ K.1).card
      ≤ ∑ K : CliqueSet n k, (1 / (n.choose k : ℝ)) *
          ∑ T ∈ U.powerset, (if T ⊆ K.1 then g T.card else 0) :=
        sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (h1 K) (by positivity)
    _ = ∑ T ∈ U.powerset, ∑ K : CliqueSet n k, (1 / (n.choose k : ℝ)) *
          (if T ⊆ K.1 then g T.card else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ T ∈ U.powerset, g T.card * ((k.choose T.card : ℝ) / n.choose T.card) :=
        sum_congr rfl h2
    _ = _ := by
        rw [sum_powerset_apply_card (fun t => g t * ((k.choose t : ℝ) / n.choose t))]
        simp [nsmul_eq_mul]

theorem walsh_plant_out (K : Finset (Fin n)) (E : Finset (Edge n)) (G : GraphSample n) :
    walshCharacter E (plantedSample K G) = walshCharacter (outPart K E) G := by
  classical
  rw [planted_walsh_restrict]
  rfl

/-- Null second moment of a sum of characters: the number of coinciding pairs. -/
theorem null_sq_sum {ι : Type*} (s : Finset ι) (g : ι → Finset (Edge n)) :
    graphMean (nullGraphLaw n) (fun G => (∑ i ∈ s, walshCharacter (g i) G) ^ 2) =
      ∑ i ∈ s, ((s.filter fun j => g j = g i).card : ℝ) := by
  classical
  have : (fun G => (∑ i ∈ s, walshCharacter (g i) G) ^ 2) = fun G => ∑ i ∈ s, (1:ℝ) *
      ∑ j ∈ s, (1:ℝ) * (walshCharacter (g i) G * walshCharacter (g j) G) := by
    funext G; rw [sq, sum_mul_sum]; simp
  rw [this, graphMean_lincomb]
  refine sum_congr rfl fun i _ => ?_
  rw [graphMean_lincomb]
  simp_rw [null_walsh_orthogonal]
  simp [sum_boole, eq_comm]

/-- The hub-block statistic. -/
noncomputable def hubStat (n v w : ℕ) : GraphSample n → ℝ :=
  fun G => ∑ E ∈ hubBlock n v w, walshCharacter E G

theorem hubBlock_nonempty_edges {v w : ℕ} (hv : 1 ≤ v) {E : Finset (Edge n)}
    (hE : E ∈ hubBlock n v w) : E ≠ ∅ := by
  rintro rfl
  have := (mem_hubBlock hE).1
  simp [incidentVertices] at this
  omega

theorem twAtMost_mono {E : Finset (Edge n)} {w W : ℕ} (h : twAtMost E w) (hW : w ≤ W) :
    twAtMost E W := by
  obtain ⟨ι, hι, T, bag, hT, h1, h2, h3, h4⟩ := h
  exact ⟨ι, hι, T, bag, hT, h1, h2, h3, fun i => (h4 i).trans (by omega)⟩

/-- The hub statistic lies in `T_W` for every `W ≥ w`. -/
theorem hubStat_mem {v w W : ℕ} (hW : w ≤ W) : hubStat n v w ∈ twSpan n W := by
  classical
  have hsum : hubStat n v w = ∑ E ∈ hubBlock n v w, walshCharacter E := by
    funext G; simp [hubStat, Finset.sum_apply]
  rw [hsum]
  apply Submodule.sum_mem
  intro E hE
  apply Submodule.subset_span
  refine ⟨E, ?_, rfl⟩
  simp only [twFamily, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact twAtMost_mono (hubBlock_tw hE) hW

theorem hubStat_eq (v w : ℕ) : hubStat n v w =
    fun G => ∑ E ∈ hubBlock n v w, (fun _ => (1:ℝ)) E * walshCharacter E G := by
  funext G; simp [hubStat]

theorem empty_not_mem_hubBlock {v w : ℕ} (hv : 1 ≤ v) : (∅ : Finset (Edge n)) ∉ hubBlock n v w :=
  fun h => hubBlock_nonempty_edges hv h rfl

/-- Null moments: `E_P F - E_Q F = |𝓗| C(k,v)/C(n,v)` and `Var_Q F = |𝓗|`. -/
theorem hub_null_moments {k v w : ℕ} (hk : k ≤ n) (hv : 1 ≤ v) :
    meanGap (plantedGraphLaw n k hk) (nullGraphLaw n) (hubStat n v w) =
      ((hubBlock n v w).card : ℝ) * ((k.choose v : ℝ) / n.choose v) ∧
    graphVariance (nullGraphLaw n) (hubStat n v w) = (hubBlock n v w).card := by
  obtain ⟨h1, h2⟩ := walsh_comb_moments (plantedGraphLaw n k hk) (hubBlock n v w) (fun _ => 1)
  rw [erase_eq_of_notMem (empty_not_mem_hubBlock hv)] at h1 h2
  have e : hubStat n v w = fun G => ∑ E ∈ hubBlock n v w, 1 * walshCharacter E G := by
    funext G; simp [hubStat]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [h1]
    have : ∀ E ∈ hubBlock n v w, 1 * graphMean (plantedGraphLaw n k hk) (walshCharacter E) =
        (k.choose v : ℝ) / n.choose v := by
      intro E hE; rw [one_mul, planted_walsh_mean, (mem_hubBlock hE).1]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  · rw [h2]; simp

theorem hub_planted_mean {k v w : ℕ} (hk : k ≤ n) :
    graphMean (plantedGraphLaw n k hk) (hubStat n v w) =
      ((hubBlock n v w).card : ℝ) * ((k.choose v : ℝ) / n.choose v) := by
  have := graphMean_lincomb (plantedGraphLaw n k hk) (hubBlock n v w) (fun _ => (1:ℝ)) walshCharacter
  rw [← hubStat_eq] at this
  rw [this, sum_congr rfl fun E hE => by rw [one_mul, planted_walsh_mean, (mem_hubBlock hE).1]]
  simp

/-- For a fixed clique set `K`, the conditional second moment. -/
theorem hub_cond_second {k v w : ℕ} (K : Finset (Fin n)) (hK : K.card = k) :
    graphMean (nullGraphLaw n) (fun G => (hubStat n v w (plantedSample K G)) ^ 2) ≤
      ((k.choose v : ℝ) * (hubTemplate v w).card) ^ 2 +
        ∑ E ∈ hubBlock n v w, (if (incidentVertices E ∩ K).card < v then
          (k.choose (incidentVertices E ∩ K).card : ℝ) *
            2 ^ hubEdgeCount (incidentVertices E ∩ K).card w else 0) := by
  classical
  have hrw : (fun G => (hubStat n v w (plantedSample K G)) ^ 2) =
      fun G => (∑ E ∈ hubBlock n v w, walshCharacter (outPart K E) G) ^ 2 := by
    funext G; simp only [hubStat, walsh_plant_out]
  rw [hrw, null_sq_sum]
  set 𝓗 := hubBlock n v w
  set I := 𝓗.filter fun E => incidentVertices E ⊆ K
  have hI : (I.card : ℝ) = k.choose v * (hubTemplate v w).card := by
    rw [card_hubBlock_inside, hK]; push_cast; ring
  rw [← sum_filter_add_sum_filter_not 𝓗 (fun E => incidentVertices E ⊆ K)]
  apply add_le_add
  · have : ∀ E ∈ I, ((𝓗.filter fun E' => outPart K E' = outPart K E).card : ℝ) = I.card := by
      intro E hE
      have hE0 : outPart K E = ∅ := (outPart_eq_empty_iff K E).2 (mem_filter.1 hE).2
      congr 2
      ext E'
      simp only [mem_filter, hE0, outPart_eq_empty_iff, I]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← hI]; ring_nf; exact le_rfl
  · calc _ ≤ ∑ E ∈ 𝓗.filter (fun E => ¬ incidentVertices E ⊆ K),
          (if (incidentVertices E ∩ K).card < v then
            (k.choose (incidentVertices E ∩ K).card : ℝ) *
              2 ^ hubEdgeCount (incidentVertices E ∩ K).card w else 0) := by
          refine sum_le_sum fun E hE => ?_
          obtain ⟨hEH, hEK⟩ := mem_filter.1 hE
          have hlt : (incidentVertices E ∩ K).card < v := by
            rw [← (mem_hubBlock hEH).1]
            refine card_lt_card ⟨inter_subset_left, fun h => hEK ?_⟩
            exact fun x hx => (mem_inter.1 (h hx)).2
          rw [if_pos hlt, ← hK]
          exact_mod_cast collision_count K hEH
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => by split_ifs <;> positivity

/-- **Planted variance of the hub statistic.** For `1 ≤ v ≤ k ≤ n`,
`Var_P F ≤ |𝓗| ∑_{t<v} C(v,t) C(k,t)² 2^{m(t)} / C(n,t)`. -/
theorem hub_planted_variance {k v w : ℕ} (hk : k ≤ n) (hv : 1 ≤ v) (hvk : v ≤ k) :
    graphVariance (plantedGraphLaw n k hk) (hubStat n v w) ≤
      (hubBlock n v w).card * ∑ t ∈ range v, (v.choose t : ℝ) *
        ((k.choose t : ℝ) * 2 ^ hubEdgeCount t w * ((k.choose t : ℝ) / n.choose t)) := by
  classical
  set 𝓗 := hubBlock n v w
  set g : ℕ → ℝ := fun t => if t < v then (k.choose t : ℝ) * 2 ^ hubEdgeCount t w else 0
  have hg : ∀ t, 0 ≤ g t := fun t => by simp only [g]; split_ifs <;> positivity
  have hcn : (0:ℝ) < n.choose v := by exact_mod_cast Nat.choose_pos (hvk.trans hk)
  have hμ : graphMean (plantedGraphLaw n k hk) (hubStat n v w) =
      (k.choose v : ℝ) * (hubTemplate v w).card := by
    rw [hub_planted_mean, card_hubBlock]; push_cast; field_simp
  rw [graphVariance_eq, hμ, planted_mean_avg]
  have hsecond : ∀ K : CliqueSet n k, (1 / (n.choose k : ℝ)) *
      graphMean (nullGraphLaw n) (fun G => (hubStat n v w (plantedSample K.1 G)) ^ 2) ≤
      (1 / (n.choose k : ℝ)) * (((k.choose v : ℝ) * (hubTemplate v w).card) ^ 2 +
        ∑ E ∈ 𝓗, g (incidentVertices E ∩ K.1).card) :=
    fun K => mul_le_mul_of_nonneg_left (hub_cond_second K.1 K.2) (by positivity)
  have hcard : (Fintype.card (CliqueSet n k) : ℝ) = n.choose k := by
    rw [cliqueSet_card]
  have hnk : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  calc ∑ K : CliqueSet n k, 1 / (n.choose k : ℝ) *
        graphMean (nullGraphLaw n) (fun G => hubStat n v w (plantedSample K.1 G) ^ 2) -
        ((k.choose v : ℝ) * (hubTemplate v w).card) ^ 2
      ≤ ∑ K : CliqueSet n k, (1 / (n.choose k : ℝ)) *
          (((k.choose v : ℝ) * (hubTemplate v w).card) ^ 2 +
            ∑ E ∈ 𝓗, g (incidentVertices E ∩ K.1).card) -
          ((k.choose v : ℝ) * (hubTemplate v w).card) ^ 2 := by
        gcongr with K; exact hub_cond_second K.1 K.2
    _ = ∑ E ∈ 𝓗, ∑ K : CliqueSet n k, (1 / (n.choose k : ℝ)) *
          g (incidentVertices E ∩ K.1).card := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]
        rw [sum_const, card_univ, nsmul_eq_mul, hcard]
        have hN : (n.choose k : ℝ) * (1 / (n.choose k : ℝ) *
            ((k.choose v : ℝ) * (hubTemplate v w).card) ^ 2) =
            ((k.choose v : ℝ) * (hubTemplate v w).card) ^ 2 := by field_simp
        rw [hN, add_sub_cancel_left]
        exact sum_comm
    _ ≤ ∑ E ∈ 𝓗, ∑ t ∈ range (v + 1), (v.choose t : ℝ) *
          (g t * ((k.choose t : ℝ) / n.choose t)) := by
        refine sum_le_sum fun E hE => ?_
        have hEv := (mem_hubBlock hE).1
        have := avg_inter_le hk (incidentVertices E) (by rw [hEv]; exact hvk) g hg
        rwa [hEv] at this
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, sum_range_succ]
        simp only [g, lt_irrefl, if_false, zero_mul, mul_zero, add_zero]
        congr 1
        refine sum_congr rfl fun t ht => ?_
        rw [if_pos (mem_range.1 ht)]

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
