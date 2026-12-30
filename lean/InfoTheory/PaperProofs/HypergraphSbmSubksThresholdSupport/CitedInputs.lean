import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Components
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Progeny

/-! The one published theorem used as a hypothesis: the local limit of component sizes in
sparse binomial random uniform hypergraphs. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n : ℕ}

/-- Expected proportion of the vertices of `S` whose component has exactly `j` vertices, in the
binomial random `d`-uniform hypergraph on `S` with edge probability `x`. -/
noncomputable def componentProfile (d : ℕ) (S : Finset (Fin n)) (x : ℝ) (j : ℕ) : ℝ :=
  edgeExp (powersetCard d S) (fun _ => x)
    (fun H => ((S.filter fun v => (component H v).card = j).card : ℝ)) / S.card

/-- **Cited theorem (Poisson hypertree limit of component sizes).** In the binomial random
`d`-uniform hypergraph on `m → ∞` vertices whose mean vertex degree tends to `s`, the expected
proportion of vertices in components of size `j` tends to the probability that the branching
process with offspring `(d - 1) · Pois s` has total progeny `j`.

This is the standard component-exploration theorem for sparse random hypergraphs; see
J. Schmidt-Pruzan and E. Shamir, "Component structure in the evolution of random hypergraphs",
Combinatorica 5 (1985) 81-94, and M. Karoński and T. Łuczak, "The phase transition in a random
hypergraph", J. Comput. Appl. Math. 142 (2002) 125-135. For edge probabilities with mean degree
exactly `s` it follows from the coupling of a bounded neighbourhood with a Poisson Galton-Watson
hypertree in S. Pal and Y. Zhu, "Community detection in the sparse hypergraph stochastic block
model", Random Struct. Algorithms 59 (2021) 407-463, Theorem 5.2 (arXiv:1904.05981), with equal
within- and between-block rates, since the event that the component has `j` vertices is
determined by the ball of radius `j + 1`. That theorem assumes `d ≥ 3`. For `d = 2` the coupling is
E. Mossel, J. Neeman and A. Sly, "Reconstruction and estimation in the planted partition model",
Probab. Theory Relat. Fields 162 (2015) 431-461, Proposition 4.2 (arXiv:1202.1499), with equal
rates. Mean degrees that only tend to `s` reduce to this case
by a monotone coupling: the components differ, with one of size `j`, only if an additional edge
touches at most `j` given vertices, which has probability `O(j * |difference of mean degrees|)`.
(L. Stephan and Y. Zhu, "Sparse random hypergraphs", arXiv:2203.07346v4, Proposition 3, assumes
a supercritical process, so it covers only `(d - 1) * s > 1`.) The statement
below is for arbitrary vertex sets and arbitrary edge probabilities, not for the block model. -/
def PoissonHypertreeLimit (d : ℕ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ t : ℕ → ℝ, IsTotalProgeny (d - 1) s t ∧
    ∀ (S : ∀ n : ℕ, Finset (Fin n)) (x : ℕ → ℝ),
      Tendsto (fun n => (S n).card) atTop atTop →
      Tendsto (fun n => (((S n).card - 1).choose (d - 1) : ℝ) * x n) atTop (𝓝 s) →
      (∀ᶠ n in atTop, 0 ≤ x n ∧ x n ≤ 1) →
      ∀ j, Tendsto (fun n => componentProfile d (S n) (x n) j) atTop (𝓝 (t j))

theorem component_of_isolated {H : Hypergraph n} {v : Fin n} (h : ∀ e ∈ H, v ∉ e) :
    component H v = {v} := by
  ext w
  rw [Finset.mem_singleton]
  constructor
  · intro hw
    have h1 : v ∈ component H w := by rw [component_eq hw]; exact self_mem_component H v
    exact component_isolated h h1
  · rintro rfl; exact self_mem_component H w

theorem slots_through_card {d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin n)) {v : Fin n} (hv : v ∈ S) :
    ((powersetCard d S).filter fun e => v ∈ e).card = (S.card - 1).choose (d - 1) := by
  rw [← Finset.card_erase_of_mem hv, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun e _ => insert v e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_powersetCard] at he
    have hve : v ∉ e := fun h => by simpa using he.1 h
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hv (he.1.trans (Finset.erase_subset _ _)), ?_⟩,
      mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hve]; omega
  · intro e he e' he' h
    rw [Finset.mem_powersetCard] at he he'
    have hve : v ∉ e := fun h => by simpa using he.1 h
    have hve' : v ∉ e' := fun h => by simpa using he'.1 h
    rw [← Finset.erase_insert hve, ← Finset.erase_insert hve', h]
  · intro e he
    rw [Finset.mem_filter, Finset.mem_powersetCard] at he
    refine ⟨e.erase v, ?_, Finset.insert_erase he.2⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase v he.1.1, by rw [Finset.card_erase_of_mem he.2]; omega⟩

/-- A proved instance of the cited theorem: vanishing mean degree. -/
theorem poissonHypertreeLimit_degree_zero {d : ℕ} (hd : 1 ≤ d) :
    ∃ t : ℕ → ℝ, IsTotalProgeny (d - 1) 0 t ∧
      ∀ (S : ∀ n : ℕ, Finset (Fin n)) (x : ℕ → ℝ),
        Tendsto (fun n => (S n).card) atTop atTop →
        Tendsto (fun n => (((S n).card - 1).choose (d - 1) : ℝ) * x n) atTop (𝓝 0) →
        (∀ᶠ n in atTop, 0 ≤ x n ∧ x n ≤ 1) →
        ∀ j, Tendsto (fun n => componentProfile d (S n) (x n) j) atTop (𝓝 (t j)) := by
  refine ⟨_, isTotalProgeny_zero, fun S x hS hx hx01 j => ?_⟩
  -- the expected proportion of non-isolated vertices bounds the error
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hx
  filter_upwards [hx01, hS.eventually_gt_atTop 0] with n hxn hSn
  have hSn' : (0 : ℝ) < (S n).card := by exact_mod_cast hSn
  let c0 : ℝ := if j = 1 then 1 else 0
  have h1 : componentProfile d (S n) (x n) j - c0 = edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H =>
      ∑ v ∈ S n, ((if (component H v).card = j then (1 : ℝ) else 0) - c0)) / (S n).card := by
    have : (fun H : Hypergraph n => ∑ v ∈ S n,
        ((if (component H v).card = j then (1 : ℝ) else 0) - c0)) =
        fun H => ((((S n).filter fun v => (component H v).card = j).card : ℝ)) -
          (S n).card * c0 := by
      funext H
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
    rw [this]
    simp only [edgeExp_sub, edgeExp_const]
    unfold componentProfile
    field_simp
  have hbound (H : Hypergraph n) (v : Fin n) :
      |(if (component H v).card = j then (1 : ℝ) else 0) - c0| ≤
        1 - if Disjoint H ((powersetCard d (S n)).filter fun e => v ∈ e) ∧
          H ⊆ powersetCard d (S n) then 1 else 0 := by
    split_ifs with h2 h3 h3
    · have hiso : ∀ e ∈ H, v ∉ e := fun e he hve =>
        (Finset.disjoint_left.mp h3.1 he) (Finset.mem_filter.mpr ⟨h3.2 he, hve⟩)
      rw [component_of_isolated hiso, Finset.card_singleton] at h2
      simp [c0, ← h2]
    · simp only [c0]; split_ifs <;> norm_num
    · have hiso : ∀ e ∈ H, v ∉ e := fun e he hve =>
        (Finset.disjoint_left.mp h3.1 he) (Finset.mem_filter.mpr ⟨h3.2 he, hve⟩)
      rw [component_of_isolated hiso, Finset.card_singleton] at h2
      simp [c0, Ne.symm h2]
    · simp only [c0]; split_ifs <;> norm_num
  have hp0 : ∀ e ∈ powersetCard d (S n), (0 : ℝ) ≤ (fun _ => x n) e := fun _ _ => hxn.1
  have hp1 : ∀ e ∈ powersetCard d (S n), (fun _ => x n) e ≤ (1 : ℝ) := fun _ _ => hxn.2
  change ‖componentProfile d (S n) (x n) j - c0‖ ≤ _
  rw [h1, Real.norm_eq_abs, abs_div, abs_of_pos hSn', div_le_iff₀ hSn']
  have h2 (v) (hv : v ∈ S n) : edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H => 1 - if Disjoint H
      ((powersetCard d (S n)).filter fun e => v ∈ e) ∧ H ⊆ powersetCard d (S n) then 1 else 0) ≤
      ((S n).card - 1).choose (d - 1) * x n := by
    have e1 : edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H => 1 - if Disjoint H ((powersetCard d (S n)).filter fun e => v ∈ e) ∧
        H ⊆ powersetCard d (S n) then 1 else 0) =
        1 - edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H => if Disjoint H ((powersetCard d (S n)).filter fun e => v ∈ e)
          then 1 else 0) := by
      rw [← edgeExp_const (powersetCard d (S n)) (fun _ => x n) 1, ← edgeExp_sub]
      refine edgeExp_congr (fun _ _ => rfl) fun H hH => ?_
      simp only [hH, and_true, edgeExp_const]
    rw [e1, edgeExp_avoid _ (Finset.filter_subset _ _), Finset.prod_const,
      slots_through_card hd _ hv]
    have := one_sub_sum_le_prod (Finset.range (((S n).card - 1).choose (d - 1))) (fun _ => x n)
      (fun _ _ => hxn.1) fun _ _ => hxn.2
    simp only [Finset.sum_const, Finset.prod_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hup : edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H => ∑ v ∈ S n, ((if (component H v).card = j then (1 : ℝ) else 0) - c0)) ≤
      ∑ _v ∈ S n, ((S n).card - 1).choose (d - 1) * x n := by
    rw [edgeExp_sum]
    refine Finset.sum_le_sum fun v hv => le_trans (edgeExp_mono hp0 hp1 fun H _ => ?_) (h2 v hv)
    exact (le_abs_self _).trans (hbound H v)
  have hlo : -(∑ _v ∈ S n, (((S n).card - 1).choose (d - 1) * x n : ℝ)) ≤
      edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H => ∑ v ∈ S n, ((if (component H v).card = j then (1 : ℝ) else 0) - c0)) := by
    rw [neg_le, edgeExp_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have e2 : -edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H => (if (component H v).card = j then (1 : ℝ) else 0) - c0) =
        edgeExp (powersetCard d (S n)) (fun _ => x n) (fun H => -1 * ((if (component H v).card = j then (1 : ℝ) else 0) - c0)) := by
      rw [edgeExp_const_mul, neg_one_mul]
    rw [e2]
    refine le_trans (edgeExp_mono hp0 hp1 fun H _ => ?_) (h2 v hv)
    rw [neg_one_mul]; exact (neg_le_abs _).trans (hbound H v)
  rw [Finset.sum_const, nsmul_eq_mul] at hup hlo
  rw [abs_le]
  constructor <;> linarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
