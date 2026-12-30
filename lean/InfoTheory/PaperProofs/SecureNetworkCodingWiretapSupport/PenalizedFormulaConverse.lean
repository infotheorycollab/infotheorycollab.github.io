import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.InteriorShadow
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.CodeHelpers
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Theorem 1 (Part A): Penalized Entropic Objective, Off-Cone Lipschitz Bound, and Converse

Formalizes the definitions, compactness, off-cone Lipschitz continuity, attainment, and
weak-secrecy converse of Theorem 1 (`thm:penalized`) of
*Secure Network Coding for General Wiretap Collections*:
- Local-constraint penalty `penaltyD G h` and penalized rate objective `penalizedPhi G h`
- Compactness of `KmSlice m b` for `b ≥ 0`
- Off-cone Lipschitz bound: for `h ∈ KmSlice (1 + |E|) (2|E|)` and arbitrary `h'`,
  `|Φ(h) - Φ(h')| ≤ 2(1 + |E|)(1 + |E| + |T|) · ‖h - h'‖_∞` (used in Theorem 1 and Theorem 3)
- Existence of a maximizer `h* ∈ KmSlice (1 + |E|) (2|E|)` of `Φ`
- Weak-secrecy converse: `weakSecrecyCap G ≤ max_{h ∈ K_m(2|E|)} Φ(h)` (for `∅ ∈ G.wiretaps`).
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### 1. Penalized Entropic Objective `D(h)` and `Φ(h)` -/

/-- Lift an edge subset `S ⊆ Fin G.numE` into `Fin (G.numE + 1)` via `Fin.succ`
(where `0` indexes the secret `U` and `e.succ` indexes edge `e`). -/
def edgeImg {G : WiretapDAG} (S : Finset (Fin G.numE)) : Finset (Fin (G.numE + 1)) :=
  S.image Fin.succ

/-- Local-constraint penalty `D(h)` (Equation (2) of `main.tex`). -/
def penaltyD (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℝ) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
    condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e)))) +
  (∑ t ∈ G.sinks, condSetFn h {0} (edgeImg (G.inEdges t)))

/-- Numerator `f(h) = min_{Z ∈ Z} h(U | Y_Z) - D(h)` of `Φ(h)`. -/
noncomputable def penalizedNum (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℝ) : ℝ :=
  (G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z))) - penaltyD G h

/-- Denominator `g(h) = max({1} ∪ {h(Y_e) : e ∈ E})` of `Φ(h)`. -/
noncomputable def penalizedDen (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℝ) : ℝ :=
  if hE : (Finset.univ : Finset (Fin G.numE)).Nonempty then
    max 1 (Finset.univ.sup' hE (fun e : Fin G.numE => h {e.succ}))
  else 1

/-- Penalized rate objective `Φ(h) = f(h) / g(h)` (Equation (3) of `main.tex`). -/
noncomputable def penalizedPhi (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℝ) : ℝ :=
  penalizedNum G h / penalizedDen G h

/-- Explicit off-cone Lipschitz constant `M = 2(1 + |E|)(1 + |E| + |T|)`. -/
def penalizedLipschitzConst (G : WiretapDAG) : ℝ :=
  2 * (1 + (G.numE : ℝ)) * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ))

lemma one_le_penalizedDen (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℝ) :
    1 ≤ penalizedDen G h := by
  unfold penalizedDen
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma edge_le_penalizedDen (G : WiretapDAG) (h : Finset (Fin (G.numE + 1)) → ℝ) (e : Fin G.numE) :
    h {e.succ} ≤ penalizedDen G h := by
  unfold penalizedDen
  have hE : (Finset.univ : Finset (Fin G.numE)).Nonempty := ⟨e, Finset.mem_univ e⟩
  simp only [hE, ↓reduceDIte]
  exact le_trans (Finset.le_sup' (fun e' : Fin G.numE => h {e'.succ}) (Finset.mem_univ e)) (le_max_right _ _)

lemma penalizedPhi_zero (G : WiretapDAG) : penalizedPhi G (fun _ => 0) = 0 := by
  unfold penalizedPhi penalizedNum penaltyD condSetFn
  have hinf : G.wiretaps.inf' G.wiretaps_nonempty (fun _ => (0 : ℝ) - 0) = 0 := by
    simp
  simp [hinf]

/-! ### 2. Compactness of `KmSlice m b` -/

lemma isClosed_inAlmostEntropicCone (m : ℕ) :
    IsClosed { h : Finset (Fin m) → ℝ | InAlmostEntropicCone m h } := by
  rw [← isSeqClosed_iff_isClosed]
  intro u h hu hlim ε hε
  have hev : ∀ᶠ n in atTop, ∀ S : Finset (Fin m), |u n S - h S| < ε / 2 := by
    have hcoord : ∀ S : Finset (Fin m), ∀ᶠ n in atTop, |u n S - h S| < ε / 2 := fun S => by
      have hS := (tendsto_pi_nhds.mp hlim) S
      rw [Metric.tendsto_atTop] at hS
      obtain ⟨N, hN⟩ := hS (ε / 2) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        simpa [Real.dist_eq] using hN n hn⟩
    exact Filter.eventually_all.mpr hcoord
  obtain ⟨N, hN⟩ := hev.exists
  obtain ⟨h', hh', hdist⟩ := hu N (ε / 2) (by linarith)
  refine ⟨h', hh', fun S => ?_⟩
  calc |h S - h' S| = |(h S - u N S) + (u N S - h' S)| := by ring_nf
    _ ≤ |h S - u N S| + |u N S - h' S| := abs_add_le _ _
    _ = |u N S - h S| + |u N S - h' S| := by rw [abs_sub_comm]
    _ < ε / 2 + ε / 2 := add_lt_add (hN S) (hdist S)
    _ = ε := by ring

/-- `K_m(b) = { h ∈ K_m : h([m]) ≤ b }` is compact in `ℝ^{2^m}` for every `b ≥ 0`. -/
theorem isCompact_KmSlice (m : ℕ) {b : ℝ} (hb : 0 ≤ b) : IsCompact (KmSlice m b) := by
  have hclosed : IsClosed (KmSlice m b) := by
    unfold KmSlice
    exact (isClosed_inAlmostEntropicCone m).inter
      (isClosed_le (continuous_apply Finset.univ) continuous_const)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Finset (Fin m) => Set.Icc (0 : ℝ) b) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun h hh S _ => ?_
  have hp := almostEntropic_isPolymatroid hh.1
  constructor
  · have h1 := hp.2.1 ∅ S (Finset.empty_subset S)
    rw [hp.1] at h1; exact h1
  · exact le_trans (hp.2.1 S Finset.univ (Finset.subset_univ S)) hh.2

/-! ### 3. Off-Cone Lipschitz Bound for `Φ(h)` (used in Theorems 1 & 3) -/

private lemma abs_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {c : ℝ} (hfg : ∀ i ∈ s, |f i - g i| ≤ c) :
    |s.inf' hs f - s.inf' hs g| ≤ c := by
  rw [abs_le]
  constructor
  · have h1 : s.inf' hs g - c ≤ s.inf' hs f := by
      refine Finset.le_inf' hs _ fun i hi => ?_
      have := (abs_le.mp (hfg i hi)).1
      have hgi : s.inf' hs g ≤ g i := Finset.inf'_le g hi
      linarith
    linarith
  · have h2 : s.inf' hs f - c ≤ s.inf' hs g := by
      refine Finset.le_inf' hs _ fun i hi => ?_
      have := (abs_le.mp (hfg i hi)).2
      have hfi : s.inf' hs f ≤ f i := Finset.inf'_le f hi
      linarith
    linarith

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {c : ℝ} (hfg : ∀ i ∈ s, |f i - g i| ≤ c) :
    |s.sup' hs f - s.sup' hs g| ≤ c := by
  rw [abs_le]
  constructor
  · have h1 : s.sup' hs g ≤ s.sup' hs f + c := by
      refine Finset.sup'_le hs _ fun i hi => ?_
      have := (abs_le.mp (hfg i hi)).1
      have hfi : f i ≤ s.sup' hs f := Finset.le_sup' f hi
      linarith
    linarith
  · have h2 : s.sup' hs f ≤ s.sup' hs g + c := by
      refine Finset.sup'_le hs _ fun i hi => ?_
      have := (abs_le.mp (hfg i hi)).2
      have hgi : g i ≤ s.sup' hs g := Finset.le_sup' g hi
      linarith
    linarith

set_option maxHeartbeats 800000 in
/-- For every `h ∈ K_m(2|E|)` and arbitrary `h' : Finset (Fin (1 + |E|)) → ℝ`,
`|Φ(h) - Φ(h')| ≤ 2(1 + |E|)(1 + |E| + |T|) · ‖h - h'‖_∞`. -/
theorem penalizedPhi_lipschitz_off_cone (G : WiretapDAG)
    {h : Finset (Fin (G.numE + 1)) → ℝ} (hh : h ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ)))
    (h' : Finset (Fin (G.numE + 1)) → ℝ) :
    |penalizedPhi G h - penalizedPhi G h'| ≤ penalizedLipschitzConst G * supDist h h' := by
  have hp := almostEntropic_isPolymatroid hh.1
  have hcond_lip : ∀ A B : Finset (Fin (G.numE + 1)),
      |condSetFn h A B - condSetFn h' A B| ≤ 2 * supDist h h' := by
    intro A B
    unfold condSetFn
    calc |(h (A ∪ B) - h B) - (h' (A ∪ B) - h' B)|
        = |(h (A ∪ B) - h' (A ∪ B)) - (h B - h' B)| := by ring_nf
      _ ≤ |h (A ∪ B) - h' (A ∪ B)| + |h B - h' B| := abs_sub _ _
      _ ≤ supDist h h' + supDist h h' := add_le_add (abs_sub_le_supDist h h' _) (abs_sub_le_supDist h h' _)
      _ = 2 * supDist h h' := by ring
  have hcond_bounds : ∀ A B : Finset (Fin (G.numE + 1)),
      0 ≤ condSetFn h A B ∧ condSetFn h A B ≤ 2 * (G.numE : ℝ) := by
    intro A B
    unfold condSetFn
    have h1 := hp.2.1 B (A ∪ B) Finset.subset_union_right
    have h2 := hp.2.1 (A ∪ B) Finset.univ (Finset.subset_univ _)
    have h3 := hp.2.1 ∅ B (Finset.empty_subset B)
    rw [hp.1] at h3
    exact ⟨by linarith, by linarith [hh.2]⟩
  -- 1. |f(h)| ≤ 2|E|(|E| + |T|)
  have hf_abs : |penalizedNum G h| ≤ 2 * (G.numE : ℝ) * ((G.numE : ℝ) + (G.sinks.card : ℝ)) := by
    have hmin_nn : 0 ≤ G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) :=
      Finset.le_inf' G.wiretaps_nonempty _ fun Z _ => (hcond_bounds _ _).1
    have hmin_le : G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) ≤
        2 * (G.numE : ℝ) := by
      obtain ⟨Z₀, hZ₀⟩ := G.wiretaps_nonempty
      exact le_trans (Finset.inf'_le _ hZ₀) (hcond_bounds _ _).2
    have hD_nn : 0 ≤ penaltyD G h := by
      unfold penaltyD
      exact add_nonneg
        (Finset.sum_nonneg fun e _ => (hcond_bounds _ _).1)
        (Finset.sum_nonneg fun t _ => (hcond_bounds _ _).1)
    have hD_le : penaltyD G h ≤ 2 * (G.numE : ℝ) * ((G.numE : ℝ) + (G.sinks.card : ℝ)) := by
      unfold penaltyD
      have h1 : ∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
          condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e))) ≤
          ((Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card : ℝ) * (2 * (G.numE : ℝ)) := by
        calc _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source), (2 * (G.numE : ℝ)) :=
              Finset.sum_le_sum fun e _ => (hcond_bounds _ _).2
          _ = _ := by simp
      have h1card : ((Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card : ℝ) ≤ (G.numE : ℝ) := by
        have : (Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card ≤ G.numE := by
          calc _ ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_filter_le _ _
            _ = G.numE := by simp
        exact_mod_cast this
      have h2 : ∑ t ∈ G.sinks, condSetFn h {0} (edgeImg (G.inEdges t)) ≤
          (G.sinks.card : ℝ) * (2 * (G.numE : ℝ)) := by
        calc _ ≤ ∑ _t ∈ G.sinks, (2 * (G.numE : ℝ)) := Finset.sum_le_sum fun t _ => (hcond_bounds _ _).2
          _ = _ := by simp
      have hE_nn : (0 : ℝ) ≤ 2 * (G.numE : ℝ) := by positivity
      have h1' : ((Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card : ℝ) * (2 * (G.numE : ℝ)) ≤
          (G.numE : ℝ) * (2 * (G.numE : ℝ)) := mul_le_mul_of_nonneg_right h1card hE_nn
      linarith
    have hT_ge1 : (1 : ℝ) ≤ (G.sinks.card : ℝ) := by
      have : 1 ≤ G.sinks.card := Finset.one_le_card.mpr G.sinks_nonempty
      exact_mod_cast this
    have hE_nn : (0 : ℝ) ≤ (G.numE : ℝ) := Nat.cast_nonneg _
    unfold penalizedNum
    rw [abs_le]
    constructor <;> nlinarith
  -- 2. |f(h) - f(h')| ≤ 2(1 + |E| + |T|) * supDist h h'
  have hf_lip : |penalizedNum G h - penalizedNum G h'| ≤
      2 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) * supDist h h' := by
    have hmin_lip : |G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) -
        G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h' {0} (edgeImg Z))| ≤ 2 * supDist h h' :=
      abs_inf'_sub_inf'_le G.wiretaps G.wiretaps_nonempty _ _ fun Z _ => hcond_lip _ _
    have hD_lip : |penaltyD G h - penaltyD G h'| ≤ 2 * ((G.numE : ℝ) + (G.sinks.card : ℝ)) * supDist h h' := by
      unfold penaltyD
      have h1 : |∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e))) -
          ∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e)))| ≤
          2 * (G.numE : ℝ) * supDist h h' := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source), _|
            ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
                |condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e))) -
                 condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source), (2 * supDist h h') :=
              Finset.sum_le_sum fun e _ => hcond_lip _ _
          _ = ((Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card : ℝ) * (2 * supDist h h') := by simp
          _ ≤ (G.numE : ℝ) * (2 * supDist h h') := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (supDist_nonneg h h'))
              have : (Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card ≤ G.numE := by
                calc _ ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_filter_le _ _
                  _ = G.numE := by simp
              exact_mod_cast this
          _ = 2 * (G.numE : ℝ) * supDist h h' := by ring
      have h2 : |∑ t ∈ G.sinks, condSetFn h {0} (edgeImg (G.inEdges t)) -
          ∑ t ∈ G.sinks, condSetFn h' {0} (edgeImg (G.inEdges t))| ≤
          2 * (G.sinks.card : ℝ) * supDist h h' := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ t ∈ G.sinks, _|
            ≤ ∑ t ∈ G.sinks, |condSetFn h {0} (edgeImg (G.inEdges t)) -
                condSetFn h' {0} (edgeImg (G.inEdges t))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t ∈ G.sinks, (2 * supDist h h') := Finset.sum_le_sum fun t _ => hcond_lip _ _
          _ = 2 * (G.sinks.card : ℝ) * supDist h h' := by simp; ring
      have htri : |(∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e))) +
            ∑ t ∈ G.sinks, condSetFn h {0} (edgeImg (G.inEdges t))) -
          (∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e))) +
            ∑ t ∈ G.sinks, condSetFn h' {0} (edgeImg (G.inEdges t)))| ≤
          |∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e))) -
           ∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e)))| +
          |∑ t ∈ G.sinks, condSetFn h {0} (edgeImg (G.inEdges t)) -
           ∑ t ∈ G.sinks, condSetFn h' {0} (edgeImg (G.inEdges t))| := by
        have hEq : (∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e))) +
            ∑ t ∈ G.sinks, condSetFn h {0} (edgeImg (G.inEdges t))) -
          (∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e))) +
            ∑ t ∈ G.sinks, condSetFn h' {0} (edgeImg (G.inEdges t))) =
          (∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e))) -
           ∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
            condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e)))) +
          (∑ t ∈ G.sinks, condSetFn h {0} (edgeImg (G.inEdges t)) -
           ∑ t ∈ G.sinks, condSetFn h' {0} (edgeImg (G.inEdges t))) := by ring
        rw [hEq]; exact abs_add_le _ _
      linarith
    unfold penalizedNum
    have htri : |(G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) - penaltyD G h) -
        (G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h' {0} (edgeImg Z)) - penaltyD G h')| ≤
        |G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) -
         G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h' {0} (edgeImg Z))| +
        |penaltyD G h - penaltyD G h'| := by
      have hEq : (G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) - penaltyD G h) -
          (G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h' {0} (edgeImg Z)) - penaltyD G h') =
          (G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) -
           G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h' {0} (edgeImg Z))) -
          (penaltyD G h - penaltyD G h') := by ring
      rw [hEq]; exact abs_sub _ _
    linarith
  -- 3. |g(h) - g(h')| ≤ supDist h h'
  have hg_lip : |penalizedDen G h - penalizedDen G h'| ≤ supDist h h' := by
    unfold penalizedDen
    split_ifs with hE
    · have hmax : ∀ a b : ℝ, |max 1 a - max 1 b| ≤ |a - b| := fun a b => by
        rw [abs_le]; constructor <;> [skip; skip]
        · have h1 := le_max_left (1 : ℝ) a; have h2 := le_max_right (1 : ℝ) a
          have h3 := le_max_left (1 : ℝ) b; have h4 := le_max_right (1 : ℝ) b
          rcases le_total 1 b with hb | hb <;> [rw [max_eq_right hb]; rw [max_eq_left hb]] <;>
            linarith [neg_abs_le (a - b), le_abs_self (a - b)]
        · have h1 := le_max_left (1 : ℝ) a; have h2 := le_max_right (1 : ℝ) a
          have h3 := le_max_left (1 : ℝ) b; have h4 := le_max_right (1 : ℝ) b
          rcases le_total 1 a with ha | ha <;> [rw [max_eq_right ha]; rw [max_eq_left ha]] <;>
            linarith [neg_abs_le (a - b), le_abs_self (a - b)]
      exact le_trans (hmax _ _) (abs_sup'_sub_sup'_le Finset.univ hE _ _ fun e _ => abs_sub_le_supDist h h' _)
    · simpa using supDist_nonneg h h'
  -- 4. Combine using g(h), g(h') ≥ 1
  have hg1 : 1 ≤ penalizedDen G h := one_le_penalizedDen G h
  have hg2 : 1 ≤ penalizedDen G h' := one_le_penalizedDen G h'
  have hg1_pos : 0 < penalizedDen G h := by linarith
  have hg2_pos : 0 < penalizedDen G h' := by linarith
  have hsplit : penalizedPhi G h - penalizedPhi G h' =
      (penalizedNum G h - penalizedNum G h') / penalizedDen G h' +
      penalizedNum G h * ((penalizedDen G h' - penalizedDen G h) / (penalizedDen G h * penalizedDen G h')) := by
    unfold penalizedPhi
    have h1 := hg1_pos.ne'
    have h2 := hg2_pos.ne'
    field_simp; ring
  rw [hsplit]
  have hterm1 : |(penalizedNum G h - penalizedNum G h') / penalizedDen G h'| ≤
      |penalizedNum G h - penalizedNum G h'| := by
    rw [abs_div, abs_of_pos hg2_pos]
    exact div_le_self (abs_nonneg _) hg2
  have hterm2 : |penalizedNum G h * ((penalizedDen G h' - penalizedDen G h) /
      (penalizedDen G h * penalizedDen G h'))| ≤
      |penalizedNum G h| * |penalizedDen G h - penalizedDen G h'| := by
    rw [abs_mul, abs_div, abs_sub_comm, abs_of_pos (mul_pos hg1_pos hg2_pos)]
    have hprod1 : 1 ≤ penalizedDen G h * penalizedDen G h' := by nlinarith
    exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hprod1) (abs_nonneg _)
  have hprod_le : |penalizedNum G h| * |penalizedDen G h - penalizedDen G h'| ≤
      (2 * (G.numE : ℝ) * ((G.numE : ℝ) + (G.sinks.card : ℝ))) * supDist h h' :=
    mul_le_mul hf_abs hg_lip (abs_nonneg _) (by positivity)
  have hsum_le : |penalizedPhi G h - penalizedPhi G h'| ≤
      (2 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) +
       2 * (G.numE : ℝ) * ((G.numE : ℝ) + (G.sinks.card : ℝ))) * supDist h h' := by
    rw [hsplit]
    calc |(penalizedNum G h - penalizedNum G h') / penalizedDen G h' +
            penalizedNum G h * ((penalizedDen G h' - penalizedDen G h) / (penalizedDen G h * penalizedDen G h'))|
        ≤ |(penalizedNum G h - penalizedNum G h') / penalizedDen G h'| +
          |penalizedNum G h * ((penalizedDen G h' - penalizedDen G h) / (penalizedDen G h * penalizedDen G h'))| :=
            abs_add_le _ _
      _ ≤ |penalizedNum G h - penalizedNum G h'| + |penalizedNum G h| * |penalizedDen G h - penalizedDen G h'| :=
            add_le_add hterm1 hterm2
      _ ≤ _ := by linarith
  have hconst_le : 2 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) +
      2 * (G.numE : ℝ) * ((G.numE : ℝ) + (G.sinks.card : ℝ)) ≤ penalizedLipschitzConst G := by
    unfold penalizedLipschitzConst
    have hE_nn : (0 : ℝ) ≤ (G.numE : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact le_trans (by rw [← hsplit]; exact hsum_le)
    (mul_le_mul_of_nonneg_right hconst_le (supDist_nonneg h h'))

/-- `Φ` is continuous on `KmSlice (1 + |E|) (2|E|)` and attains its maximum there. -/
theorem penalizedPhi_attains_max (G : WiretapDAG) :
    ∃ hStar ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ)),
      ∀ h ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ)), penalizedPhi G h ≤ penalizedPhi G hStar := by
  have hcomp : IsCompact (KmSlice (G.numE + 1) (2 * (G.numE : ℝ))) :=
    isCompact_KmSlice (G.numE + 1) (by positivity)
  have hne : (KmSlice (G.numE + 1) (2 * (G.numE : ℝ))).Nonempty := by
    refine ⟨fun _ => 0, fun ε hε => ⟨fun _ => 0, zero_isEntropic _, fun _ => by simpa using hε⟩, by positivity⟩
  have hcont : ContinuousOn (penalizedPhi G) (KmSlice (G.numE + 1) (2 * (G.numE : ℝ))) := by
    rw [Metric.continuousOn_iff]
    intro h hh ε hε
    set M := penalizedLipschitzConst G
    have hMpos : 0 < M := by
      unfold M penalizedLipschitzConst
      have hT : (1 : ℝ) ≤ (G.sinks.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr G.sinks_nonempty
      have hE : (0 : ℝ) ≤ (G.numE : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine ⟨ε / M, div_pos hε hMpos, fun h' _ hdist => ?_⟩
    rw [Real.dist_eq]
    have hsup : supDist h h' < ε / M := by
      unfold supDist
      rw [Finset.sup'_lt_iff]
      intro A _
      have hA := dist_le_pi_dist h h' A
      rw [Real.dist_eq, dist_comm] at hA
      linarith
    have hlip := penalizedPhi_lipschitz_off_cone G hh h'
    calc |penalizedPhi G h' - penalizedPhi G h|
        = |penalizedPhi G h - penalizedPhi G h'| := abs_sub_comm _ _
      _ ≤ M * supDist h h' := hlip
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hsup hMpos
      _ = ε := mul_div_cancel₀ ε hMpos.ne'
  obtain ⟨hStar, hhStar, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨hStar, hhStar, fun h hh => hmax hh⟩

/-- Maximum value `max_{h ∈ K_m(2|E|)} Φ(h)`. -/
noncomputable def penalizedMax (G : WiretapDAG) : ℝ :=
  sSup (penalizedPhi G '' KmSlice (G.numE + 1) (2 * (G.numE : ℝ)))

lemma penalizedPhi_le_penalizedMax (G : WiretapDAG) {h : Finset (Fin (G.numE + 1)) → ℝ}
    (hh : h ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ))) :
    penalizedPhi G h ≤ penalizedMax G := by
  obtain ⟨hStar, hhStar, hmax⟩ := penalizedPhi_attains_max G
  refine le_csSup ⟨penalizedPhi G hStar, ?_⟩ ⟨h, hh, rfl⟩
  rintro _ ⟨h', hh', rfl⟩
  exact hmax h' hh'

lemma exists_eq_penalizedMax (G : WiretapDAG) :
    ∃ hStar ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ)), penalizedPhi G hStar = penalizedMax G := by
  obtain ⟨hStar, hhStar, hmax⟩ := penalizedPhi_attains_max G
  refine ⟨hStar, hhStar, le_antisymm (penalizedPhi_le_penalizedMax G hhStar) ?_⟩
  refine csSup_le ⟨penalizedPhi G hStar, ⟨hStar, hhStar, rfl⟩⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  exact hmax h hh

lemma zero_le_penalizedMax (G : WiretapDAG) : 0 ≤ penalizedMax G := by
  have h0 : (fun _ : Finset (Fin (G.numE + 1)) => (0 : ℝ)) ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ)) :=
    ⟨fun ε hε => ⟨fun _ => 0, zero_isEntropic _, fun _ => by simpa using hε⟩, by positivity⟩
  rw [← penalizedPhi_zero G]
  exact penalizedPhi_le_penalizedMax G h0

/-! ### 4. Weak-Secrecy Converse (`C_s^w(G) ≤ penalizedMax G`) -/

/-- Coordinate alphabet type for a wiretap code: `Fin K` at `0`, `Fin n → Bool` at `e.succ`. -/
abbrev codeAlphabet (G : WiretapDAG) (n K : ℕ) (i : Fin (G.numE + 1)) : Type :=
  Fin.cases (Fin K) (fun _ => Fin n → Bool) i

instance instFintypeCodeAlphabet (G : WiretapDAG) (n K : ℕ) (i : Fin (G.numE + 1)) :
    Fintype (codeAlphabet G n K i) :=
  Fin.cases (motive := fun i => Fintype (codeAlphabet G n K i))
    (inferInstance : Fintype (Fin K)) (fun _ => (inferInstance : Fintype (Fin n → Bool))) i

private lemma probDist_map_comp_pfc {δ ε ζ : Type*} [Fintype δ] [Fintype ε] [Fintype ζ]
    (D : ProbDist δ) (f₁ : δ → ε) (f₂ : ε → ζ) :
    (D.map f₁).map f₂ = D.map (f₂ ∘ f₁) := by
  classical
  ext z
  simp only [ProbDist.map]
  trans (∑ y : ε, ∑ x : δ, if f₂ y = z ∧ f₁ x = y then D.pmf x else 0)
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : f₂ y = z
    · rw [if_pos hy]
      refine Finset.sum_congr rfl fun x _ => by by_cases hx : f₁ x = y <;> simp [hx, hy]
    · rw [if_neg hy]; symm; exact Finset.sum_eq_zero fun x _ => by simp [hy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (f₁ x)]
  · by_cases h : f₂ (f₁ x) = z <;> simp [h]
  · intro y _ hy; rw [if_neg (fun h => hy h.2.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_fst_eq_map_pfc {α β : Type*} [Fintype α] [Fintype β] (D : ProbDist (α × β)) :
    D.fst = D.map Prod.fst := by
  classical
  ext a; simp only [ProbDist.fst, ProbDist.map, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by rw [if_neg ha']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_snd_eq_map_pfc {α β : Type*} [Fintype α] [Fintype β] (D : ProbDist (α × β)) :
    D.snd = D.map Prod.snd := by
  classical
  ext b; simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; rw [if_neg hb']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The subset entropy vector of a wiretap code `c` lies in `Γ*_{1 + |E|}`. -/
lemma wiretapCode_entropy_isEntropic {G : WiretapDAG} {n K : ℕ} (c : WiretapCode G n K) :
    let toVec : Fin K × Fin c.numRand → (∀ i : Fin (G.numE + 1), codeAlphabet G n K i) :=
      fun p i => Fin.cases p.1 (fun e => c.evalEdge p.1 p.2 e) i
    IsEntropicVector (G.numE + 1) (subsetEntropy (c.inputDist.map toVec)) := by
  intro toVec
  -- Embed each codeAlphabet i into Fin k where k = max K (2^n)
  let k : ℕ := max K (2 ^ n)
  have hK_le : K ≤ k := le_max_left _ _
  have h2n_le : 2 ^ n ≤ k := le_max_right _ _
  let eB : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
  let emb : ∀ i : Fin (G.numE + 1), codeAlphabet G n K i → Fin k := fun i =>
    Fin.cases (motive := fun i => codeAlphabet G n K i → Fin k)
      (fun m : Fin K => ⟨m.1, lt_of_lt_of_le m.2 hK_le⟩)
      (fun _ (y : Fin n → Bool) => ⟨(eB y).1, lt_of_lt_of_le (eB y).2 h2n_le⟩)
      i
  have hemb_inj : ∀ i, Function.Injective (emb i) := by
    intro i
    refine Fin.cases (motive := fun i => Function.Injective (emb i)) ?_ ?_ i
    · intro m₁ m₂ h
      have hv := congr_arg Fin.val h
      exact Fin.ext hv
    · intro e y₁ y₂ h
      have hv := congr_arg Fin.val h
      exact eB.injective (Fin.ext hv)
  let P : ProbDist (Fin (G.numE + 1) → Fin k) :=
    c.inputDist.map (fun p i => emb i (toVec p i))
  refine ⟨k, P, fun S => ?_⟩
  unfold subsetEntropy subsetEntropyVec
  have hcomp : P.map (fun x (i : S) => x i.1) =
      ((c.inputDist.map toVec).map (fun x (i : S) => x i.1)).map (fun y (i : S) => emb i.1 (y i)) := by
    simp only [P, probDist_map_comp_pfc]; rfl
  rw [hcomp]
  have hinjS : Function.Injective (fun (y : (i : S) → codeAlphabet G n K i.1) (i : S) => emb i.1 (y i)) := by
    intro y₁ y₂ hEq
    funext i
    exact hemb_inj i.1 (congr_fun hEq i)
  exact (shannonEntropy_map_injective _ hinjS).symm

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (Converse):** For every wiretap DAG `G` with `∅ ∈ G.wiretaps`,
`weakSecrecyCap G ≤ penalizedMax G`. -/
theorem theorem1_converse (G : WiretapDAG) (hEmpty : ∅ ∈ G.wiretaps) :
    weakSecrecyCap G ≤ penalizedMax G := by
  refine csSup_le ⟨0, zero_weaklyAchievable G⟩ fun R hR => ?_
  by_cases hE0 : G.numE = 0
  · have hle := weaklyAchievable_le_numE G hR
    rw [hE0, Nat.cast_zero] at hle
    have hR0 : R = 0 := le_antisymm hle hR.1
    rw [hR0]; exact zero_le_penalizedMax G
  · obtain ⟨hR0, n, hn, c, herr, hleak⟩ := hR
    have hR_le_E : R ≤ (G.numE : ℝ) := weaklyAchievable_le_numE G ⟨hR0, n, hn, c, herr, hleak⟩
    -- Define normalized entropy vectors h^(j) ∈ K_m
    let α (j : ℕ) := codeAlphabet G (n j) (2 ^ Nat.ceil ((n j : ℝ) * R))
    let toVec (j : ℕ) : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand →
        (∀ i : Fin (G.numE + 1), α j i) :=
      fun p i => Fin.cases p.1 (fun e => (c j).evalEdge p.1 p.2 e) i
    let Hraw (j : ℕ) : Finset (Fin (G.numE + 1)) → ℝ :=
      subsetEntropy ((c j).inputDist.map (toVec j))
    let hseq (j : ℕ) : Finset (Fin (G.numE + 1)) → ℝ :=
      fun S => if n j = 0 then 0 else Hraw j S / (n j : ℝ)
    -- Show hseq j ∈ KmSlice (1 + |E|) (2|E| + 1) for all j
    have hhseq_mem : ∀ j, hseq j ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ) + 1) := by
      intro j
      by_cases hnj : n j = 0
      · refine ⟨?_, by simp [hseq, hnj]; positivity⟩
        have : hseq j = fun _ => 0 := funext fun S => by simp [hseq, hnj]
        rw [this]
        exact fun ε hε => ⟨fun _ => 0, zero_isEntropic _, fun _ => by simpa using hε⟩
      · have hnj_pos : 0 < n j := Nat.pos_of_ne_zero hnj
        have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hnj_pos
        have hent : IsEntropicVector (G.numE + 1) (Hraw j) := wiretapCode_entropy_isEntropic (c j)
        have hKm : InAlmostEntropicCone (G.numE + 1) (hseq j) := by
          have heq : hseq j = fun S => ((n j : ℝ)⁻¹) * Hraw j S := by
            funext S; simp [hseq, hnj, div_eq_mul_inv, mul_comm]
          rw [heq]
          exact almostEntropic_smul (fun ε hε => ⟨Hraw j, hent, fun _ => by simpa using hε⟩) (by positivity)
        refine ⟨hKm, ?_⟩
        -- Bound Hraw j univ ≤ Hraw j {0} + ∑ e, Hraw j {e.succ} ≤ (n j * R + 1) + n j * |E|
        have hp := entropic_isPolymatroid hent
        have hsubadd : ∀ S : Finset (Fin (G.numE + 1)), Hraw j S ≤ ∑ i ∈ S, Hraw j {i} := by
          intro S
          induction S using Finset.induction with
          | empty => simp [hp.1]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have hsm := hp.2.2 {a} s
            have hu : ({a} : Finset (Fin (G.numE + 1))) ∪ s = insert a s := Finset.singleton_union _ _
            have hi : ({a} : Finset (Fin (G.numE + 1))) ∩ s = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
              rintro rfl; exact ha
            rw [hu, hi, hp.1, add_zero] at hsm
            linarith
        have hcard_bound : ∀ i : Fin (G.numE + 1), Hraw j {i} ≤ log2 (Fintype.card (α j i) : ℝ) := by
          intro i
          unfold Hraw subsetEntropy
          haveI : Nonempty (α j i) :=
            Fin.cases (motive := fun i => Nonempty (α j i)) ⟨⟨0, (c j).K_pos⟩⟩ (fun _ => ⟨fun _ => false⟩) i
          haveI : Nonempty ((k : ({i} : Finset (Fin (G.numE + 1)))) → α j k.1) :=
            ⟨fun k => by have hk : k.1 = i := Finset.mem_singleton.mp k.2; exact hk.symm ▸ Classical.arbitrary (α j i)⟩
          have hle := shannonEntropy_le_log2_card (((c j).inputDist.map (toVec j)).map (fun x (k : ({i} : Finset _)) => x k.1))
          have hc : Fintype.card ((k : ({i} : Finset (Fin (G.numE + 1)))) → α j k.1) = Fintype.card (α j i) := by
            let e1 : ((k : ({i} : Finset (Fin (G.numE + 1)))) → α j k.1) ≃ α j i :=
              { toFun := fun f => f ⟨i, by simp⟩
                invFun := fun v ⟨k, hk⟩ => by
                  have : k = i := Finset.mem_singleton.mp hk; subst this; exact v
                left_inv := fun f => by
                  funext ⟨k, hk⟩; have : k = i := Finset.mem_singleton.mp hk; subst this; rfl
                right_inv := fun _ => rfl }
            exact Fintype.card_congr e1
          rwa [hc] at hle
        have h0_le : Hraw j {0} ≤ (n j : ℝ) * R + 1 := by
          have h1 := hcard_bound 0
          have hc : Fintype.card (α j 0) = 2 ^ Nat.ceil ((n j : ℝ) * R) := by
            change Fintype.card (Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) = _; simp
          rw [hc] at h1
          have hlog : log2 ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n j : ℝ) * R) : ℝ) := by
            unfold log2; push_cast; rw [Real.log_pow]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
          rw [hlog] at h1
          have hceil := (Nat.ceil_lt_add_one (mul_nonneg hnjR.le hR0)).le
          linarith
        have he_le : ∀ e : Fin G.numE, Hraw j {e.succ} ≤ (n j : ℝ) := by
          intro e
          have h1 := hcard_bound e.succ
          have hc : Fintype.card (α j e.succ) = 2 ^ (n j) := by
            change Fintype.card (Fin (n j) → Bool) = _; simp
          rw [hc] at h1
          have hlog : log2 ((2 ^ (n j) : ℕ) : ℝ) = (n j : ℝ) := by
            unfold log2; push_cast; rw [Real.log_pow]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
          linarith
        have huniv : Hraw j Finset.univ ≤ (n j : ℝ) * R + 1 + (G.numE : ℝ) * (n j : ℝ) := by
          have hs := hsubadd Finset.univ
          rw [Fin.sum_univ_succ] at hs
          have hsum_e : ∑ e : Fin G.numE, Hraw j {e.succ} ≤ (G.numE : ℝ) * (n j : ℝ) := by
            calc _ ≤ ∑ _e : Fin G.numE, (n j : ℝ) := Finset.sum_le_sum fun e _ => he_le e
              _ = (G.numE : ℝ) * (n j : ℝ) := by simp
          linarith
        simp only [hseq, hnj, ↓reduceIte]
        rw [div_le_iff₀ hnjR]
        have h1_le_nj : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hnj_pos
        nlinarith
    -- Extract convergent subsequence hseq (φ k) → h* in compact KmSlice (1 + |E|) (2|E| + 1)
    have hcomp := isCompact_KmSlice (G.numE + 1) (by positivity : (0 : ℝ) ≤ 2 * (G.numE : ℝ) + 1)
    obtain ⟨hStar, hhStar_big, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hhseq_mem
    have hlim_coord : ∀ S : Finset (Fin (G.numE + 1)), Tendsto (fun k => hseq (φ k) S) atTop (nhds (hStar S)) :=
      fun S => (tendsto_pi_nhds.mp hφ_lim) S
    have hn_sub : Tendsto (fun k => n (φ k)) atTop atTop := hn.comp hφ_mono.tendsto_atTop
    -- 1. hStar {e.succ} ≤ 1 for all e
    have hStar_edge : ∀ e : Fin G.numE, hStar {e.succ} ≤ 1 := by
      intro e
      have hev : ∀ᶠ k in atTop, hseq (φ k) {e.succ} ≤ 1 := by
        filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk
        have hk_ne : n (φ k) ≠ 0 := Nat.ne_of_gt hk
        have hkR : (0 : ℝ) < (n (φ k) : ℝ) := Nat.cast_pos.mpr hk
        simp only [hseq, hk_ne, ↓reduceIte]
        rw [div_le_one hkR]
        unfold Hraw subsetEntropy
        haveI : Nonempty ((i : ({e.succ} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) :=
          ⟨fun i => by
            have hi : i.1 = e.succ := Finset.mem_singleton.mp i.2
            have hv : α (φ k) e.succ := fun _ => false
            exact hi.symm ▸ hv⟩
        have hle := shannonEntropy_le_log2_card (((c (φ k)).inputDist.map (toVec (φ k))).map
          (fun x (i : ({e.succ} : Finset _)) => x i.1))
        have hc : Fintype.card ((i : ({e.succ} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) = 2 ^ (n (φ k)) := by
          let e1 : ((i : ({e.succ} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃ (Fin (n (φ k)) → Bool) :=
            { toFun := fun f => f ⟨e.succ, by simp⟩
              invFun := fun v ⟨i, hi⟩ => by
                have : i = e.succ := Finset.mem_singleton.mp hi; subst this; exact v
              left_inv := fun f => by
                funext ⟨i, hi⟩; have : i = e.succ := Finset.mem_singleton.mp hi; subst this; rfl
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr e1]; simp
        rw [hc] at hle
        have hlog : log2 ((2 ^ (n (φ k)) : ℕ) : ℝ) = (n (φ k) : ℝ) := by
          unfold log2; push_cast; rw [Real.log_pow]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
        linarith
      exact le_of_tendsto (hlim_coord {e.succ}) hev
    -- 2. Non-source relay conditional entropies are 0 for every code, hence 0 in hStar
    have hStar_relay : ∀ e : Fin G.numE, G.tail e ≠ G.source →
        condSetFn hStar {e.succ} (edgeImg (G.inEdges (G.tail e))) = 0 := by
      intro e he
      have hzero : ∀ j, condSetFn (hseq j) {e.succ} (edgeImg (G.inEdges (G.tail e))) = 0 := by
        intro j
        by_cases hnj : n j = 0
        · simp [condSetFn, hseq, hnj]
        · simp only [condSetFn, hseq, hnj, ↓reduceIte]
          rw [← sub_div]
          suffices hEq : Hraw j ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) =
              Hraw j (edgeImg (G.inEdges (G.tail e))) by rw [hEq, sub_self, zero_div]
          have h1 : Hraw j (edgeImg (G.inEdges (G.tail e))) ≤ Hraw j ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) :=
            (entropic_isPolymatroid (wiretapCode_entropy_isEntropic (c j))).2.1 _ _ Finset.subset_union_right
          have h2 : Hraw j ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) ≤ Hraw j (edgeImg (G.inEdges (G.tail e))) := by
            unfold Hraw subsetEntropy
            -- Show projection onto {e.succ} ∪ inEdges is a deterministic function of projection onto inEdges
            let f : ((i : edgeImg (G.inEdges (G.tail e))) → α j i.1) →
                ((i : ({e.succ} ∪ edgeImg (G.inEdges (G.tail e)) : Finset (Fin (G.numE + 1)))) → α j i.1) :=
              fun y ⟨i, hi⟩ =>
                if hmem : i ∈ edgeImg (G.inEdges (G.tail e)) then y ⟨i, hmem⟩
                else
                  have hi_eq : i = e.succ := by
                    rcases Finset.mem_union.mp hi with h1 | h2
                    · exact Finset.mem_singleton.mp h1
                    · exact absurd h2 hmem
                  have hval : α j e.succ := (c j).relay e he (fun e' he' =>
                    y ⟨e'.succ, Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩⟩)
                  hi_eq.symm ▸ hval
            have hmap : (((c j).inputDist.map (toVec j)).map
                (fun x (i : edgeImg (G.inEdges (G.tail e))) => x i.1)).map f =
                ((c j).inputDist.map (toVec j)).map
                  (fun x (i : ({e.succ} ∪ edgeImg (G.inEdges (G.tail e)) : Finset _)) => x i.1) := by
              simp only [probDist_map_comp_pfc]
              congr 1; funext p
              funext ⟨i, hi⟩
              dsimp only [Function.comp_apply, f]
              split_ifs with hmem
              · rfl
              · have hi_eq : i = e.succ := by
                  rcases Finset.mem_union.mp hi with h1 | h2
                  · exact Finset.mem_singleton.mp h1
                  · exact absurd h2 hmem
                subst hi_eq
                change (c j).relay e he (fun e' _ => (c j).evalEdge p.1 p.2 e') = (c j).evalEdge p.1 p.2 e
                exact (WiretapCode.evalEdge_relay (c j) p.1 p.2 e he).symm
            rw [← hmap]
            exact shannonEntropy_map_le f _
          linarith
      have hlim_c : Tendsto (fun k => condSetFn (hseq (φ k)) {e.succ} (edgeImg (G.inEdges (G.tail e))))
          atTop (nhds (condSetFn hStar {e.succ} (edgeImg (G.inEdges (G.tail e))))) :=
        (hlim_coord _).sub (hlim_coord _)
      have hconst : (fun k => condSetFn (hseq (φ k)) {e.succ} (edgeImg (G.inEdges (G.tail e)))) = fun _ => 0 :=
        funext fun k => hzero (φ k)
      rw [hconst] at hlim_c
      exact tendsto_nhds_unique hlim_c tendsto_const_nhds
    -- 3. Sink conditional entropies vanish in hStar by Fano's inequality
    have hStar_sink : ∀ t ∈ G.sinks, condSetFn hStar {0} (edgeImg (G.inEdges t)) = 0 := by
      intro t ht
      have hge0 : 0 ≤ condSetFn hStar {0} (edgeImg (G.inEdges t)) := by
        unfold condSetFn
        have hp := almostEntropic_isPolymatroid hhStar_big.1
        linarith [hp.2.1 (edgeImg (G.inEdges t)) ({0} ∪ edgeImg (G.inEdges t)) Finset.subset_union_right]
      have hle0 : condSetFn hStar {0} (edgeImg (G.inEdges t)) ≤ 0 := by
        have hstep : ∀ k, 0 < n (φ k) →
            condSetFn (hseq (φ k)) {0} (edgeImg (G.inEdges t)) ≤
              (1 : ℝ) / (n (φ k) : ℝ) +
              (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ)) := by
          intro k hnk
          have hnk_ne : n (φ k) ≠ 0 := Nat.ne_of_gt hnk
          have hnkR : (0 : ℝ) < (n (φ k) : ℝ) := Nat.cast_pos.mpr hnk
          simp only [condSetFn, hseq, hnk_ne, ↓reduceIte]
          rw [← sub_div, div_le_iff₀ hnkR]
          -- Identify Hraw (φ k) ({0} ∪ edgeImg (inEdges t)) - Hraw (φ k) (edgeImg (inEdges t)) = condEntropy (sinkJointDist t)
          have hcond_eq : Hraw (φ k) ({0} ∪ edgeImg (G.inEdges t)) - Hraw (φ k) (edgeImg (G.inEdges t)) =
              condEntropy ((c (φ k)).sinkJointDist t) := by
            unfold Hraw subsetEntropy condEntropy WiretapCode.sinkJointDist
            let eIn : ((i : edgeImg (G.inEdges t)) → α (φ k) i.1) ≃
                ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin (n (φ k)) → Bool)) :=
              { toFun := fun f e => f ⟨e.1.succ, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
                invFun := fun g ⟨i, hi⟩ =>
                  Fin.cases (motive := fun i => i ∈ edgeImg (G.inEdges t) → α (φ k) i)
                    (fun h0 => absurd (by rcases Finset.mem_image.mp h0 with ⟨e, _, heq⟩; exact Fin.succ_ne_zero e heq) (by simp))
                    (fun e hi' => g ⟨e, by
                      rcases Finset.mem_image.mp hi' with ⟨e', he', heq⟩
                      exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
                left_inv := fun f => by
                  funext ⟨i, hi⟩
                  rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩; rfl
                right_inv := fun g => by funext ⟨e, he⟩; rfl }
            let ePair : ((i : ({0} ∪ edgeImg (G.inEdges t) : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃
                (Fin (2 ^ Nat.ceil ((n (φ k) : ℝ) * R)) ×
                 ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin (n (φ k)) → Bool))) :=
              { toFun := fun f => (f ⟨0, by simp⟩, fun e => f ⟨e.1.succ, Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩)
                invFun := fun q ⟨i, hi⟩ =>
                  Fin.cases (fun _ => q.1) (fun e hi' => q.2 ⟨e, by
                    rcases Finset.mem_union.mp hi' with h1 | h2
                    · exact absurd (Finset.mem_singleton.mp h1) (Fin.succ_ne_zero e)
                    · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩
                      exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
                left_inv := fun f => by
                  funext ⟨i, hi⟩
                  cases i using Fin.cases with
                  | zero => rfl
                  | succ e => rfl
                right_inv := fun ⟨m, g⟩ => by ext <;> rfl }
            have hmap1 : (((c (φ k)).inputDist.map (toVec (φ k))).map
                (fun x (i : ({0} ∪ edgeImg (G.inEdges t) : Finset _)) => x i.1)).map ePair =
                (c (φ k)).inputDist.map (fun p => (p.1, fun e : G.inEdges t => (c (φ k)).evalEdge p.1 p.2 e.1)) := by
              simp only [probDist_map_comp_pfc]; rfl
            have hmap2 : (((c (φ k)).inputDist.map (toVec (φ k))).map
                (fun x (i : edgeImg (G.inEdges t)) => x i.1)).map eIn =
                ((c (φ k)).inputDist.map (fun p => (p.1, fun e : G.inEdges t => (c (φ k)).evalEdge p.1 p.2 e.1))).snd := by
              rw [probDist_snd_eq_map_pfc]; simp only [probDist_map_comp_pfc]; rfl
            rw [← shannonEntropy_map_equiv ePair, hmap1, ← shannonEntropy_map_equiv eIn, hmap2]
          rw [hcond_eq]
          have hfano := wiretapCode_fano (c (φ k)) t ht
          have hlogK : log2 ((2 ^ Nat.ceil ((n (φ k) : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n (φ k) : ℝ) * R) : ℝ) := by
            unfold log2; push_cast; rw [Real.log_pow]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
          rw [hlogK] at hfano
          have hceil := (Nat.ceil_lt_add_one (mul_nonneg hnkR.le hR0)).le
          have hPe0 := (c (φ k)).sinkErrorProb_nonneg t ht
          have hmul : (1 / (n (φ k) : ℝ) + (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ))) * (n (φ k) : ℝ) =
              1 + (c (φ k)).sinkErrorProb t ht * ((n (φ k) : ℝ) * R + 1) := by field_simp
          rw [hmul]
          nlinarith
        have hlim_lhs : Tendsto (fun k => condSetFn (hseq (φ k)) {0} (edgeImg (G.inEdges t)))
            atTop (nhds (condSetFn hStar {0} (edgeImg (G.inEdges t)))) :=
          (hlim_coord _).sub (hlim_coord _)
        have hinv : Tendsto (fun k => (1 : ℝ) / (n (φ k) : ℝ)) atTop (nhds 0) :=
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_sub)).congr fun k => (one_div _).symm
        have hlim_rhs : Tendsto (fun k => (1 : ℝ) / (n (φ k) : ℝ) +
            (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ))) atTop (nhds 0) := by
          have herr_sub := (herr t ht).comp hφ_mono.tendsto_atTop
          have h1 := herr_sub.mul ((tendsto_const_nhds (x := R)).add hinv)
          simpa using hinv.add h1
        have hev : ∀ᶠ k in atTop, condSetFn (hseq (φ k)) {0} (edgeImg (G.inEdges t)) ≤
            (1 : ℝ) / (n (φ k) : ℝ) + (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ)) := by
          filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk
          exact hstep k hk
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
      exact le_antisymm hle0 hge0
    -- 4. Therefore D(hStar) = 0, penalizedDen G hStar = 1, and hStar ∈ KmSlice (1 + |E|) (2|E|)
    have hD_zero : penaltyD G hStar = 0 := by
      unfold penaltyD
      rw [Finset.sum_eq_zero (fun e he => hStar_relay e (Finset.mem_filter.mp he).2),
          Finset.sum_eq_zero (fun t ht => hStar_sink t ht), add_zero]
    have hDen_one : penalizedDen G hStar = 1 := by
      apply le_antisymm _ (one_le_penalizedDen G hStar)
      unfold penalizedDen
      split_ifs with hE
      · exact max_le le_rfl (Finset.sup'_le hE _ fun e _ => hStar_edge e)
      · exact le_rfl
    have hStar_mem : hStar ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ)) := by
      refine ⟨hhStar_big.1, ?_⟩
      obtain ⟨t₀, ht₀⟩ := G.sinks_nonempty
      have hp := almostEntropic_isPolymatroid hhStar_big.1
      have hsub1 : hStar Finset.univ ≤ hStar (edgeImg Finset.univ) + condSetFn hStar {0} (edgeImg (G.inEdges t₀)) := by
        -- hStar univ = hStar ({0} ∪ edgeImg univ) ≤ hStar (edgeImg univ) + hStar ({0} ∪ edgeImg (inEdges t₀)) - hStar (edgeImg (inEdges t₀))
        have hu1 : ({0} ∪ edgeImg (Finset.univ : Finset (Fin G.numE)) : Finset (Fin (G.numE + 1))) = Finset.univ := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [edgeImg]
        have hsm := hp.2.2 (edgeImg Finset.univ) ({0} ∪ edgeImg (G.inEdges t₀))
        have hu2 : edgeImg (Finset.univ : Finset (Fin G.numE)) ∪ ({0} ∪ edgeImg (G.inEdges t₀)) = Finset.univ := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [edgeImg]
        have hi2 : edgeImg (G.inEdges t₀) ⊆ edgeImg (Finset.univ : Finset (Fin G.numE)) ∩ ({0} ∪ edgeImg (G.inEdges t₀)) := by
          intro i hi
          exact Finset.mem_inter.mpr ⟨Finset.image_subset_image (Finset.subset_univ _) hi, Finset.mem_union_right _ hi⟩
        have hmono := hp.2.1 _ _ hi2
        rw [hu2] at hsm
        unfold condSetFn
        linarith
      rw [hStar_sink t₀ ht₀, add_zero] at hsub1
      have hsub2 : ∀ S : Finset (Fin G.numE), hStar (edgeImg S) ≤ ∑ e ∈ S, hStar {e.succ} := by
        intro S
        induction S using Finset.induction with
        | empty => simp [edgeImg, hp.1]
        | insert e s he ih =>
          rw [Finset.sum_insert he]
          have hsm := hp.2.2 {e.succ} (edgeImg s)
          have hu : ({e.succ} : Finset _) ∪ edgeImg s = edgeImg (insert e s) := by
            simp [edgeImg, Finset.image_insert]
          have hi : ({e.succ} : Finset _) ∩ edgeImg s = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro rfl hmem
            rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
            exact he ((Fin.succ_injective _ heq) ▸ he')
          rw [hu, hi, hp.1, add_zero] at hsm
          linarith
      have hsum_le : ∑ e : Fin G.numE, hStar {e.succ} ≤ (G.numE : ℝ) := by
        calc _ ≤ ∑ _e : Fin G.numE, (1 : ℝ) := Finset.sum_le_sum fun e _ => hStar_edge e
          _ = (G.numE : ℝ) := by simp
      have hE_nn : (0 : ℝ) ≤ (G.numE : ℝ) := Nat.cast_nonneg _
      linarith [hsub2 Finset.univ]
    -- 5. For every Z ∈ G.wiretaps, condSetFn hStar {0} (edgeImg Z) ≥ R
    have hStar_tap : ∀ Z ∈ G.wiretaps, R ≤ condSetFn hStar {0} (edgeImg Z) := by
      intro Z hZ
      have hstep : ∀ k, 0 < n (φ k) →
          R - (c (φ k)).wiretapLeakage Z / (n (φ k) : ℝ) ≤
            condSetFn (hseq (φ k)) {0} (edgeImg Z) := by
        intro k hnk
        have hnk_ne : n (φ k) ≠ 0 := Nat.ne_of_gt hnk
        have hnkR : (0 : ℝ) < (n (φ k) : ℝ) := Nat.cast_pos.mpr hnk
        simp only [condSetFn, hseq, hnk_ne, ↓reduceIte]
        -- Identify Hraw (φ k) {0} - (Hraw (φ k) ({0} ∪ edgeImg Z) - Hraw (φ k) (edgeImg Z)) = wiretapLeakage Z
        have hmi_eq : Hraw (φ k) {0} + Hraw (φ k) (edgeImg Z) - Hraw (φ k) ({0} ∪ edgeImg Z) =
            (c (φ k)).wiretapLeakage Z := by
          unfold Hraw subsetEntropy WiretapCode.wiretapLeakage WiretapCode.tapJointDist mutualInfo
          let eZ : ((i : edgeImg Z) → α (φ k) i.1) ≃
              ({ e : Fin G.numE // e ∈ Z } → (Fin (n (φ k)) → Bool)) :=
            { toFun := fun f e => f ⟨e.1.succ, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
              invFun := fun g ⟨i, hi⟩ =>
                Fin.cases (motive := fun i => i ∈ edgeImg Z → α (φ k) i)
                  (fun h0 => absurd (by rcases Finset.mem_image.mp h0 with ⟨e, _, heq⟩; exact Fin.succ_ne_zero e heq) (by simp))
                  (fun e hi' => g ⟨e, by
                    rcases Finset.mem_image.mp hi' with ⟨e', he', heq⟩
                    exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
              left_inv := fun f => by
                funext ⟨i, hi⟩; rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩; rfl
              right_inv := fun g => by funext ⟨e, he⟩; rfl }
          let ePair : ((i : ({0} ∪ edgeImg Z : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃
              (Fin (2 ^ Nat.ceil ((n (φ k) : ℝ) * R)) ×
               ({ e : Fin G.numE // e ∈ Z } → (Fin (n (φ k)) → Bool))) :=
            { toFun := fun f => (f ⟨0, by simp⟩, fun e => f ⟨e.1.succ, Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩)
              invFun := fun q ⟨i, hi⟩ =>
                Fin.cases (fun _ => q.1) (fun e hi' => q.2 ⟨e, by
                  rcases Finset.mem_union.mp hi' with h1 | h2
                  · exact absurd (Finset.mem_singleton.mp h1) (Fin.succ_ne_zero e)
                  · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩
                    exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
              left_inv := fun f => by
                funext ⟨i, hi⟩
                cases i using Fin.cases with
                | zero => rfl
                | succ e => rfl
              right_inv := fun ⟨m, g⟩ => by ext <;> rfl }
          let e0 : ((i : ({0} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃
              Fin (2 ^ Nat.ceil ((n (φ k) : ℝ) * R)) :=
            { toFun := fun f => f ⟨0, by simp⟩
              invFun := fun m ⟨i, hi⟩ => by
                have : i = 0 := Finset.mem_singleton.mp hi; subst this; exact m
              left_inv := fun f => by
                funext ⟨i, hi⟩; have : i = 0 := Finset.mem_singleton.mp hi; subst this; rfl
              right_inv := fun _ => rfl }
          have hmap1 : (((c (φ k)).inputDist.map (toVec (φ k))).map
              (fun x (i : ({0} ∪ edgeImg Z : Finset _)) => x i.1)).map ePair =
              (c (φ k)).inputDist.map (fun p => (p.1, fun e : Z => (c (φ k)).evalEdge p.1 p.2 e.1)) := by
            simp only [probDist_map_comp_pfc]; rfl
          have hmap2 : (((c (φ k)).inputDist.map (toVec (φ k))).map
              (fun x (i : edgeImg Z) => x i.1)).map eZ =
              ((c (φ k)).inputDist.map (fun p => (p.1, fun e : Z => (c (φ k)).evalEdge p.1 p.2 e.1))).snd := by
            rw [probDist_snd_eq_map_pfc]; simp only [probDist_map_comp_pfc]; rfl
          have hmap0 : (((c (φ k)).inputDist.map (toVec (φ k))).map
              (fun x (i : ({0} : Finset _)) => x i.1)).map e0 =
              ((c (φ k)).inputDist.map (fun p => (p.1, fun e : Z => (c (φ k)).evalEdge p.1 p.2 e.1))).fst := by
            rw [probDist_fst_eq_map_pfc]; simp only [probDist_map_comp_pfc]; rfl
          rw [← shannonEntropy_map_equiv ePair, hmap1, ← shannonEntropy_map_equiv eZ, hmap2,
              ← shannonEntropy_map_equiv e0, hmap0]
        have h0_ge : (n (φ k) : ℝ) * R ≤ Hraw (φ k) {0} := by
          obtain ⟨t₀, _⟩ := G.sinks_nonempty
          have hfst := sinkJointDist_fst_entropy (c (φ k)) t₀
          have hlogK : log2 ((2 ^ Nat.ceil ((n (φ k) : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n (φ k) : ℝ) * R) : ℝ) := by
            unfold log2; push_cast; rw [Real.log_pow]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
          rw [hlogK] at hfst
          have h0eq : Hraw (φ k) {0} = shannonEntropy ((c (φ k)).sinkJointDist t₀).fst := by
            unfold Hraw subsetEntropy WiretapCode.sinkJointDist
            let e0 : ((i : ({0} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃
                Fin (2 ^ Nat.ceil ((n (φ k) : ℝ) * R)) :=
              { toFun := fun f => f ⟨0, by simp⟩
                invFun := fun m ⟨i, hi⟩ => by
                  have : i = 0 := Finset.mem_singleton.mp hi; subst this; exact m
                left_inv := fun f => by
                  funext ⟨i, hi⟩; have : i = 0 := Finset.mem_singleton.mp hi; subst this; rfl
                right_inv := fun _ => rfl }
            have hmap0 : (((c (φ k)).inputDist.map (toVec (φ k))).map
                (fun x (i : ({0} : Finset _)) => x i.1)).map e0 =
                ((c (φ k)).inputDist.map (fun p => (p.1, fun e : G.inEdges t₀ => (c (φ k)).evalEdge p.1 p.2 e.1))).fst := by
              rw [probDist_fst_eq_map_pfc]; simp only [probDist_map_comp_pfc]; rfl
            rw [← shannonEntropy_map_equiv e0, hmap0]
          rw [h0eq, hfst]
          exact Nat.le_ceil _
        rw [← sub_div, le_div_iff₀ hnkR]
        have hmul : (R - (c (φ k)).wiretapLeakage Z / (n (φ k) : ℝ)) * (n (φ k) : ℝ) =
            (n (φ k) : ℝ) * R - (c (φ k)).wiretapLeakage Z := by field_simp
        rw [hmul]; linarith
      have hlim_lhs : Tendsto (fun k => R - (c (φ k)).wiretapLeakage Z / (n (φ k) : ℝ)) atTop (nhds R) := by
        simpa using (tendsto_const_nhds (x := R)).sub ((hleak Z hZ).comp hφ_mono.tendsto_atTop)
      have hlim_rhs : Tendsto (fun k => condSetFn (hseq (φ k)) {0} (edgeImg Z))
          atTop (nhds (condSetFn hStar {0} (edgeImg Z))) :=
        (hlim_coord _).sub (hlim_coord _)
      have hev : ∀ᶠ k in atTop, R - (c (φ k)).wiretapLeakage Z / (n (φ k) : ℝ) ≤
          condSetFn (hseq (φ k)) {0} (edgeImg Z) := by
        filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk
        exact hstep k hk
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
    -- 6. Conclude R ≤ penalizedPhi G hStar ≤ penalizedMax G
    have hR_le_phi : R ≤ penalizedPhi G hStar := by
      unfold penalizedPhi penalizedNum
      rw [hD_zero, hDen_one, sub_zero, div_one]
      exact Finset.le_inf' G.wiretaps_nonempty _ fun Z hZ => hStar_tap Z hZ
    exact le_trans hR_le_phi (penalizedPhi_le_penalizedMax G hStar_mem)

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
