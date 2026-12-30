import InfoTheory.PaperProofs.SymbolPairFCCSupport.Refutation
import InfoTheory.PaperProofs.SymbolPairFCCSupport.Obstructions
import InfoTheory.PaperProofs.SymbolPairFCCSupport.Encoders
import Lean.Util.CollectAxioms

/-! Theorems on systematic binary function-correcting symbol-pair codes.
Every finite obstruction, periodic codebook, and rational circulation
used below is checked by the kernel. The two explicit encoders include
the setup and emission counts of the word-RAM algorithms. -/
open Filter Real
namespace InfoTheory.PaperProofs.SymbolPairFCC

theorem boundary_gain {u v p q : Word} (h : u.length = v.length) (hk : 2 ≤ u.length)
    (hp : p.length = q.length) (hr : 1 ≤ p.length) :
    let d := diff u v
    let δ := diff p q
    dpair (u ++ p) (v ++ q) = dpair u v + walk (first δ) δ.tail +
      gain (finalBit d) (first d) (first δ) (finalBit δ) ∧
    dpair u v + walk (first δ) δ.tail + min (bit (first δ)) (bit (finalBit δ)) ≤
      dpair (u ++ p) (v ++ q) := by
  dsimp only
  rw [dist_append h,dpair]
  have h1 := diff_len h
  have h2 := diff_len hp
  generalize diff u v = d at *
  generalize diff p q = δ at *
  cases d with
  | nil => simp at h1;omega
  | cons a d =>
    cases δ with
    | nil => simp at h2;omega
    | cons b δ => exact ⟨exact_cyclic_boundary_gain a b d δ,worst_boundary_gain a b d δ⟩

theorem pad_embedding (j n : ℕ) :
    Set.InjOn (pad j n) {x | j+1 ≤ x.length} := by
  let undo (x : Word) := x.take (j+1) ++ ((x.drop (j+1)).drop n)
  have h (x : Word) (hx : j+1 ≤ x.length) : undo (pad j n x) = x := by
    have h1 : (x.take (j+1)).length = j+1 := by simp [min_eq_left hx]
    have h2 (a b : Word) (h : a.length=j+1) : undo (a++b) = a ++ b.drop n := by
      unfold undo
      rw [← h,List.take_append_length,List.drop_append_length]
    rw [pad,List.append_assoc,h2 _ _ h1]
    have h3 (l b : Word) (h : l.length=n) : (l++b).drop n = b := by
      rw [← h,List.drop_append_length]
    rw [h3 _ _ (by simp),List.take_append_drop]
  exact fun a ha b hb he => (h a ha).symm.trans ((congrArg undo he).trans (h b hb))

theorem uniform_endpoint_error {α : ℝ} (hα : 0 < α) :
    ∃ A : ℝ, ∀ᶠ t : ℕ in atTop, ∀ H : ℕ, 2/α < H →
      |eventualRate t ⌊α*t⌋₊ - t*optimum H α| ≤ A := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/α)
  obtain ⟨A,ha⟩ := endpoint_error hα hN
  refine ⟨A,?_⟩
  filter_upwards [ha] with t ht H hH
  rw [← cp_eq hα hH,cp_eq hα hN]
  exact ht

theorem threshold_corridor {t : ℕ} (ht : 2 ≤ t) :
    (2*t+20)/13 ≤ threshold t ∧ threshold t ≤ (2*t+12)/13 + 40 := by
  exact ⟨corridor_lower Refutation.all_obstructions ht,corridor_upper ht⟩

theorem small_weights {k : ℕ} :
    (5 ≤ k → redundancy k 2 1 = 4) ∧ (7 ≤ k → redundancy k 3 1 = 6) ∧
    (8 ≤ k → redundancy k 4 1 = 8) ∧
    (8 ≤ k → 10 ≤ redundancy k 5 1 ∧ redundancy k 5 1 ≤ 11) ∧
    (9 ≤ k → 12 ≤ redundancy k 6 1) := by
  exact small_weight Refutation.all_obstructions

theorem exact_thresholds :
    threshold 1 = 1 ∧
    (∀ t, 2 ≤ t → t ≤ 6 → threshold t = 2) ∧
    (∀ t, 7 ≤ t → t ≤ 9 → threshold t = 2 ∨ threshold t = 3) ∧
    threshold 10 = 3 := by
  exact small_thresholds Refutation.all_obstructions

/-- Width of the limiting bracket relative to its upper endpoint, in percent. -/
theorem relative_width :
    0.725 < 100*(1-(8*√6/(3*π))/(2*π/3)) ∧
    100*(1-(8*√6/(3*π))/(2*π/3)) < 0.73 := by
  have hu : 8*√6/(3*π) < 2.079194 := by
    rw [div_lt_iff₀ (by positivity)]
    have h : √6 < 2.44949 := by norm_num [Real.sqrt_lt]
    linarith [pi_gt_d6]
  have h1 : (8*√6/(3*π))/(2*π/3) < 0.99275 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [pi_gt_d6]
  have h2 : 0.9927 < (8*√6/(3*π))/(2*π/3) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [pi_lt_d6,second_order.1]
  constructor <;> linarith

run_cmd do
  for result in #[``boundary_gain, ``first_bit_min,
      ``pad_embedding, ``pad_length, ``pad_weight, ``pad_endpoints, ``pad_code_distance, ``obstruction_min,
      ``flow_iff, ``optimum_attained, ``uniform_endpoint_error, ``cp_limit, ``cp_eq,
      ``cp_mono, ``cp_convex, ``cp_piecewise, ``coordinate_bijection, ``extend_flow,
      ``allowed_cases, ``boundary_iff,
      ``flat, ``facet1, ``critical, ``facet2, ``cp_fourteen, ``crossover, ``bracket,
      ``threshold_spec, ``threshold_le, ``six_T1, ``six_Tge2, ``four_threshold, ``eight_threshold,
      ``threshold_corridor, ``Refutation.all_obstructions,
      ``one_error, ``four_bits, ``small_weights, ``small_bins, ``exact_thresholds,
      ``cosine_weight, ``cosine_bins, ``cp_cosine, ``et_upper, ``second_order, ``relative_width,
      ``twelve_gh, ``trace_cycle, ``powers_four, ``block_length, ``primitive_block,
      ``Frame.part_length, ``Frame.length_sum, ``Frame.shared, ``Frame.all_distinct, ``Frame.single,
      ``Register.first, ``Register.check, ``Register.Full.lookup, ``Register.Full.cycle,
      ``Work.euclid_exact, ``Work.period_cost, ``Work.trial_depth, ``Work.smallOrders, ``Work.wide_cache,
      ``Work.unique_growing, ``Work.unique_wide, ``Work.all_widths, ``Work.growing_widths,
      ``mixture_bound, ``mixture_barrier, ``stationary, ``circle_profile, ``positive_coef,
      ``total_coef, ``spectrum_mass, ``spectrum_finite, ``spectrum_support, ``spectral_identity,
      ``beta_mem, ``beta_rates, ``ball, ``center_interior, ``slack, ``profile_slack, ``dual_ceiling,
      ``sharp_ceiling, ``standalone_bound, ``standalone_ceiling, ``standalone_sharp,
      ``sine_total, ``sine_second, ``sine_distance] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SymbolPairFCC
