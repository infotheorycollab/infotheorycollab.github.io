import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Baseline

/-!
# Sanity instances for the cited inputs

Each cited input is checked on a small instance, to guard against a false or vacuous encoding:

* `CKLMSPacking Unit` and the Simonyi identity on the one-vertex graph hold outright (graph
  entropy `0`, imperfection ratio `1`);
* the Gerke–McDiarmid fractional bound holds for `K₂`;
* the premises of the Gerke–McDiarmid line-graph theorem are satisfiable (by `L(K₅)` with
  `g = 5`), and the lower half `imp ≥ g/(g-1)` of its conclusion holds there;
* the random-graph events are satisfiable and `graphProb` is a genuine probability (`= 1` for
  the sure events on one vertex).
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (CKLMSPacking packingWeight packingCost VertexTransitive fractionalChromatic
    fractionalChromatic_eq_card_div_indepNumber)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) :
    P = Q := by
  cases P; cases Q
  simp only [ProbDist.mk.injEq]
  exact funext h

theorem shannonEntropy_of_point {α : Type*} [Fintype α] [DecidableEq α] (P : ProbDist α) (a : α)
    (h : ∀ b, b ≠ a → P.pmf b = 0) : shannonEntropy P = 0 := by
  have ha : P.pmf a = 1 := by
    have := P.sum_one
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      Finset.sum_eq_zero fun b hb => h b (Finset.ne_of_mem_erase hb), add_zero] at this
  unfold shannonEntropy
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = a
  · subst hb; rw [ha]; unfold negPLogP; simp [log2]
  · rw [h b hb]; unfold negPLogP; simp

/-- The unit law. -/
theorem unit_pmf (P : ProbDist Unit) : P.pmf () = 1 := by
  have := P.sum_one; simpa using this

theorem finset_unit_cases (S : Finset Unit) : S = ∅ ∨ S = {()} := by
  by_cases h : () ∈ S
  · right; ext x; simp [h]
  · left; ext x; simp [h]

/-- Körner's graph entropy on one vertex is `0`. -/
theorem kornerGraphEntropy_unit (G : SimpleGraph Unit) (P : ProbDist Unit) :
    kornerGraphEntropy G P = 0 := by
  classical
  unfold kornerGraphEntropy
  set a0 : Unit × Finset Unit := ((), {()})
  have hset : { r : ℝ | ∃ (Q : ProbDist (Unit × Finset Unit)), Q.fst = P ∧
      (∀ v S, Q.pmf (v, S) > 0 → v ∈ S ∧ IsIndepSet G S) ∧ r = mutualInfo Q } = {0} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, -, hQ, rfl⟩
      have hz : ∀ b, b ≠ a0 → Q.pmf b = 0 := by
        rintro ⟨v, S⟩ hb
        rcases finset_unit_cases S with rfl | rfl
        · by_contra hne
          have := (hQ () ∅ (lt_of_le_of_ne (Q.nonneg _) (Ne.symm hne))).1
          simp at this
        · exact absurd rfl hb
      unfold mutualInfo
      rw [shannonEntropy_of_point Q a0 hz, shannonEntropy_of_point Q.fst () (by simp),
        shannonEntropy_of_point Q.snd {()} (by
          intro S hS
          simp only [ProbDist.snd, Fintype.univ_punit, Finset.sum_singleton]
          exact hz _ (by simp [a0, hS]))]
      ring
    · rintro rfl
      let Q0 : ProbDist (Unit × Finset Unit) :=
        { pmf := fun p => if p = a0 then 1 else 0
          nonneg := fun p => by split_ifs <;> norm_num
          sum_one := by simp }
      refine ⟨Q0, probDist_ext fun v => ?_, fun v S h => ?_, ?_⟩
      · simp only [ProbDist.fst, Q0]
        rw [Finset.sum_eq_single {()}]
        · simp [a0, Subsingleton.elim v (), unit_pmf]
        · intro S _ hS; simp [a0, hS]
        · simp
      · simp only [Q0] at h
        split_ifs at h with hp
        · simp only [a0, Prod.mk.injEq] at hp
          rw [hp.2]
          exact ⟨Finset.mem_singleton_self _, fun x _ y _ hxy => G.loopless.irrefl x
            (by rwa [Subsingleton.elim y x] at hxy)⟩
        · norm_num at h
      · unfold mutualInfo
        have hz : ∀ b, b ≠ a0 → Q0.pmf b = 0 := fun b hb => by simp [Q0, hb]
        rw [shannonEntropy_of_point Q0 a0 hz, shannonEntropy_of_point Q0.fst () (by simp),
          shannonEntropy_of_point Q0.snd {()} (by
            intro S hS
            simp only [ProbDist.snd, Fintype.univ_punit, Finset.sum_singleton]
            exact hz _ (by simp [a0, hS]))]
        ring
  rw [hset, csInf_singleton]

theorem impRatio_unit (G : SimpleGraph Unit) : impRatio G = 1 := by
  apply le_antisymm _ (one_le_impRatio G)
  refine impRatio_le_of_forall fun x hx y hy => ?_
  simp only [Fintype.univ_punit, Finset.sum_singleton]
  have h1 := qstab_le_one hx ()
  have h2 := qstab_le_one hy ()
  nlinarith [qstab_nonneg hx (), qstab_nonneg hy ()]

/-- **Sanity instance:** the Simonyi identity holds on the one-vertex graph. -/
theorem simonyi_instance (G : SimpleGraph Unit) :
    (∀ P : ProbDist Unit, deficitAt G P ≤ log2 (impRatio G)) ∧
      ∃ P : ProbDist Unit, deficitAt G P = log2 (impRatio G) := by
  have hd : ∀ P : ProbDist Unit, deficitAt G P = 0 := fun P => by
    unfold deficitAt
    rw [kornerGraphEntropy_unit, kornerGraphEntropy_unit, shannonEntropy_of_point P () (by simp)]
    ring
  have hl : log2 (impRatio G) = 0 := by rw [impRatio_unit]; simp [log2]
  exact ⟨fun P => by rw [hd, hl], ⟨ProbDist.uniform, by rw [hd, hl]⟩⟩

theorem packingWeight_le_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (Q : ProbDist (ISets G)) (v : V) : packingWeight Q v ≤ 1 := by
  rw [packingWeight_eq]
  calc ∑ s : ISets G, (if v ∈ s.set then Q.pmf s else 0) ≤ ∑ s, Q.pmf s :=
        Finset.sum_le_sum fun s _ => by split_ifs <;> simp [Q.nonneg s]
    _ = 1 := Q.sum_one

theorem packingWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (Q : ProbDist (ISets G)) (v : V) : 0 ≤ packingWeight Q v := by
  rw [packingWeight_eq]
  exact Finset.sum_nonneg fun s _ => by split_ifs <;> simp [Q.nonneg s]

/-- **Sanity instance:** the CKLMS vertex-packing formula holds on one vertex. -/
theorem cklms_instance : CKLMSPacking Unit := by
  classical
  intro G P
  rw [kornerGraphEntropy_unit]
  have hind : IsIndepSet G ({()} : Finset Unit) := fun x _ y _ hxy =>
    G.loopless.irrefl x (by rwa [Subsingleton.elim y x] at hxy)
  let s0 : ISets G := ⟨{()}, hind⟩
  have hs : ∀ s : ISets G, () ∈ s.set ↔ s = s0 := by
    intro s
    constructor
    · intro h
      apply Subtype.ext
      change s.set = {()}
      ext x; simp [Subsingleton.elim x (), h]
    · rintro rfl; exact Finset.mem_singleton_self _
  let Q0 : ProbDist (ISets G) :=
    { pmf := fun s => if s = s0 then 1 else 0
      nonneg := fun s => by split_ifs <;> norm_num
      sum_one := by simp }
  have hw0 : packingWeight Q0 () = 1 := by
    rw [packingWeight_eq]
    simp only [hs, Q0]
    simp
  refine ⟨⟨Q0, fun v _ => by rw [Subsingleton.elim v (), hw0]; norm_num, ?_⟩, ?_⟩
  · unfold packingCost
    simp [hw0, log2]
  · rintro r ⟨Q, -, rfl⟩
    unfold packingCost
    refine Finset.sum_nonneg fun v _ => mul_nonneg (P.nonneg v) ?_
    have hle := packingWeight_le_one (G := G) Q v
    have hge := packingWeight_nonneg (G := G) Q v
    have : Real.log (packingWeight Q v) ≤ 0 := Real.log_nonpos hge hle
    unfold log2
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg this hl2.le

/-- **Sanity instance:** the Gerke–McDiarmid fractional bound holds for `K₂`. -/
theorem gmFractional_instance :
    impRatio (⊤ : SimpleGraph (Fin 2)) ≤ fractionalChromatic (⊤ : SimpleGraph (Fin 2)) / 2 := by
  have hT : VertexTransitive (⊤ : SimpleGraph (Fin 2)) := fun v w =>
    ⟨⟨Equiv.swap v w, by intro a b; simp⟩, Equiv.swap_apply_left v w⟩
  have hα : indepNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    apply le_antisymm _ (one_le_indepNumber _)
    obtain ⟨S, hS, hc⟩ := exists_indepSet_card_eq_indepNumber (⊤ : SimpleGraph (Fin 2))
    rw [← hc]
    by_contra h
    push Not at h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
    exact hS a ha b hb hab
  rw [fractionalChromatic_eq_card_div_indepNumber hT, hα]
  refine impRatio_le_of_forall fun x hx y hy => ?_
  have hK : (⊤ : SimpleGraph (Fin 2)).IsClique ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) :=
    fun a _ b _ hab => hab
  have h1 := hx.2 _ hK
  have hy0 := qstab_le_one hy 0
  have hy1 := qstab_le_one hy 1
  simp only [Fin.sum_univ_two] at h1 ⊢
  norm_num
  nlinarith [qstab_nonneg hx 0, qstab_nonneg hx 1]

/-- **Sanity instance:** the premises of the Gerke–McDiarmid line-graph theorem are satisfied
by `L(K₅)` with `g = 5`, and the lower half of its conclusion holds there. -/
theorem gmLineGraph_instance :
    Nonempty (InducedEmbedding (cycleGraph 5) (⊤ : SimpleGraph (Fin 5)).lineGraph) ∧
      (∀ h : ℕ, Odd h → 5 ≤ h → h < 5 →
        IsEmpty (InducedEmbedding (cycleGraph h) (⊤ : SimpleGraph (Fin 5)).lineGraph)) ∧
      ((5 : ℕ) : ℝ) / ((5 : ℕ) - 1) ≤ impRatio (⊤ : SimpleGraph (Fin 5)).lineGraph := by
  refine ⟨⟨c5LineEmbedding le_rfl⟩, fun h _ h5 hlt => absurd hlt (by omega), ?_⟩
  have := impRatio_c5_ge.trans (impRatio_le_of_embedding (c5LineEmbedding (n := 5) le_rfl))
  norm_num at this ⊢
  exact this

/-- On one vertex every graph is `⊥`. -/
theorem graph_fin_one (G : SimpleGraph (Fin 1)) (u v : Fin 1) : ¬ G.Adj u v := by
  intro h; exact G.loopless.irrefl u (by rwa [Subsingleton.elim v u] at h)

theorem graphProb_one_of_forall {m : ℕ} {E : SimpleGraph (Fin m) → Prop} (h : ∀ G, E G) :
    graphProb m E = 1 := by
  classical
  rw [graphProb_eq]
  have : Finset.univ.filter E = Finset.univ := Finset.filter_true_of_mem fun G _ => h G
  rw [this, Finset.card_univ]
  have : (0 : ℝ) < Fintype.card (SimpleGraph (Fin m)) := by exact_mod_cast card_graphs_pos m
  field_simp

/-- **Sanity instance:** the events in the random-graph inputs are sure events on one vertex
(no edges, one colour, independent sets of size at most one). -/
theorem randomGraph_events_instance :
    graphProb 1 (fun G => HasEdgeCliqueCover G 0) = 1 ∧
      graphProb 1 (fun G => G.Colorable 1) = 1 ∧
      graphProb 1 (fun G => ∀ S : Finset (Fin 1), IsIndepSet G S → S.card ≤ 1) = 1 := by
  refine ⟨graphProb_one_of_forall fun G => ⟨Fin.elim0, fun i => i.elim0,
      fun u v h => absurd h (graph_fin_one G u v)⟩,
    graphProb_one_of_forall fun G => ⟨SimpleGraph.Coloring.mk (fun _ => 0)
      fun {u v} h => absurd h (graph_fin_one G u v)⟩,
    graphProb_one_of_forall fun G S _ => ?_⟩
  simpa using Finset.card_le_univ S

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
