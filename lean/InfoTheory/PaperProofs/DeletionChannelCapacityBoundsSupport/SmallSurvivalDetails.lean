import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.BalanceExpansion
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Curvature

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open InfoTheory Filter
open scoped Topology

/-- The explicit odd-block balance constant has an error bounded by `48/n⁴`
after subtracting the constant and quadratic terms in the manuscript. -/
theorem thm_small_survival_an_odd_remainder {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    |balanceConst n (by omega) - (4 + (4 - 2 / Real.log 2) / (n : ℝ) ^ 2)| ≤
      48 / (n : ℝ) ^ 4 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let q := ((n : ℝ) - 1) / (2 * (n : ℝ))
  have hq0 : 0 < q := div_pos (by linarith) (by positivity)
  have hq1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hprod : q * (1 - q) = ((n : ℝ) ^ 2 - 1) / (4 * (n : ℝ) ^ 2) := by
    dsimp [q]
    field_simp
    <;> ring
  have han : balanceConst n (by omega) = balanceRatio q := by
    rw [(thm_small_survival_an.2.2 n hn hodd).1]
    change 4 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) * binaryEntropy q = balanceRatio q
    unfold balanceRatio
    rw [hprod, div_div_eq_mul_div]
    ring
  have hqsub : 1 - 2 * q = 1 / (n : ℝ) := by
    dsimp [q]
    field_simp
    <;> ring
  rw [han, balanceRatio_eq_balanceNum hq0 hq1, hqsub]
  have hhalf : 1 / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn0).mpr (by linarith)
  have h := balance_log_expansion (div_nonneg zero_le_one hn0.le) hhalf
  simpa only [balanceNum, div_pow, one_pow, mul_one_div] using h

/-- Among the admissible weights, exactly the two central weights minimize
the balance ratio. They coincide for even block length. -/
theorem balanceConst_eq_iff_balanced {n j : ℕ} (hn : 2 ≤ n)
    (hj : 1 ≤ j) (hjn : j < n) :
    balanceConst n hn = balanceRatio ((j : ℝ) / (n : ℝ)) ↔
      j = n / 2 ∨ j = n - n / 2 := by
  let k := n / 2
  have hkn : k ≤ n := by dsimp [k]; omega
  have hk0 : 1 ≤ k := by dsimp [k]; omega
  have hkn' : k < n := by dsimp [k]; omega
  have hcent : 2 * k ≤ n ∧ n ≤ 2 * k + 1 := by dsimp [k]; omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkR : 2 * (k : ℝ) ≤ n := by exact_mod_cast hcent.1
  have hq0 (l : ℕ) (hl : 1 ≤ l) : 0 < (l : ℝ) / (n : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < l)) hnR
  have hq1 (l : ℕ) (hl : l < n) : (l : ℝ) / (n : ℝ) < 1 :=
    (div_lt_one hnR).mpr (Nat.cast_lt.mpr hl)
  have habs (l : ℕ) :
      |2 * ((l : ℝ) / (n : ℝ)) - 1| = |2 * (l : ℝ) - n| / (n : ℝ) := by
    rw [show 2 * ((l : ℝ) / (n : ℝ)) - 1 = (2 * (l : ℝ) - n) / (n : ℝ) by
      field_simp [hnR.ne'], abs_div, abs_of_pos hnR]
  have hsym :
      balanceRatio (((n - k : ℕ) : ℝ) / (n : ℝ)) = balanceRatio ((k : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub hkn, sub_div, div_self hnR.ne', balanceRatio_symm]
  have hstrict (l : ℕ) (hl : 1 ≤ l) (hln : l < n) (hne : ¬ (l = k ∨ l = n - k)) :
      balanceRatio ((k : ℝ) / (n : ℝ)) < balanceRatio ((l : ℝ) / (n : ℝ)) := by
    apply thm_small_survival_an.1 _ _ (hq0 k hk0) (hq1 k hkn') (hq0 l hl) (hq1 l hln)
    rw [habs, habs, div_lt_div_iff_of_pos_right hnR, abs_of_nonpos (sub_nonpos.mpr hkR)]
    have hne' : l < k ∨ n - k < l := by omega
    rcases hne' with hlo | hhi
    · have hR : (l : ℝ) < k := by exact_mod_cast hlo
      rw [abs_of_neg (by linarith)]
      linarith
    · have hR : (n : ℝ) < (l : ℝ) + k := by exact_mod_cast (by omega : n < l + k)
      rw [abs_of_pos (by linarith)]
      linarith
  have heq : balanceConst n hn = balanceRatio ((k : ℝ) / (n : ℝ)) := by
    unfold balanceConst
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hk0, hkn'⟩)) ?_
    refine Finset.le_inf' _ _ fun l hl => ?_
    by_cases h : l = k ∨ l = n - k
    · rcases h with rfl | rfl
      · exact le_rfl
      · exact hsym.ge
    · obtain ⟨hl0, hl1⟩ := Finset.mem_Ico.mp hl
      exact (hstrict l hl0 hl1 h).le
  change balanceConst n hn = balanceRatio ((j : ℝ) / (n : ℝ)) ↔ j = k ∨ j = n - k
  rw [heq]
  constructor
  · intro h
    by_contra hn'
    exact (hstrict j hj hjn hn').ne h
  · rintro (rfl | rfl)
    · rfl
    · exact hsym.symm

/-- The midpoint inequality remains strict when its left endpoint moves a
sufficiently small positive distance into the interval. -/
theorem thm_small_survival_midpoint_interior {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε < t / (n : ℝ) + ε / 2 ∧ t / (n : ℝ) + ε / 2 < 2 * t / (n : ℝ) ∧
      J n ε + J n (2 * t / (n : ℝ)) < 2 * J n (t / (n : ℝ) + ε / 2) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let p := t / (n : ℝ)
  have hp0 : 0 < p := div_pos ht hn0
  have hp1 : p < 1 := (div_lt_one hn0).mpr (by linarith)
  obtain ⟨P, hP, _⟩ := existsUnique_maximizer_J (n := n) hp0 hp1
  have hJp : ContinuousAt (J n) p :=
    (thm_differential_J_deriv (by omega) hp0 hp1 P hP).continuousAt
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hJ0 : Tendsto (J n) (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto (fun ε : ℝ => (n : ℝ) * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (n : ℝ))).mul hId
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall (J_nonneg n)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε using
      J_le_mul_p hε.1.le hε.2.le
  have hshift : Tendsto (fun ε : ℝ => p + ε / 2) (𝓝[>] 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add (hId.div_const 2)
  have hlim : Tendsto (fun ε : ℝ => 2 * J n (p + ε / 2) - (J n ε + J n (2 * t / (n : ℝ))))
      (𝓝[>] 0) (𝓝 (2 * J n p - J n (2 * t / (n : ℝ)))) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul (hJp.tendsto.comp hshift)).sub
      (hJ0.add (tendsto_const_nhds (x := J n (2 * t / (n : ℝ)))))
  have hgap : 0 < 2 * J n p - J n (2 * t / (n : ℝ)) :=
    (div_pos (sq_pos_of_pos ht) (by norm_num : (0 : ℝ) < 4)).trans_le
      (thm_small_survival_midpoint.1 n hn t ht ht8)
  filter_upwards [hlim.eventually (Ioi_mem_nhds hgap), Ioo_mem_nhdsGT hp0] with ε hε hεp
  have h2 : 2 * t / (n : ℝ) = 2 * p := by dsimp [p]; ring
  have hεlt : ε < p := hεp.2
  refine ⟨by dsimp [p] at hεlt; linarith, by rw [h2]; dsimp [p] at hεlt; linarith, ?_⟩
  exact sub_pos.mp hε

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``thm_small_survival_an_odd_remainder, ``balanceConst_eq_iff_balanced,
      ``thm_small_survival_midpoint_interior] do
    for ax in ← Lean.collectAxioms decl do
      unless ax ∈ allowed do
        throwError "{decl} uses non-standard axiom: {ax}"

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
