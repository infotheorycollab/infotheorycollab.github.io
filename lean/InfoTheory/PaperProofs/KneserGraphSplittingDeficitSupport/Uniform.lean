import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.CitedInputs

/-!
# Graph entropy under the uniform law

From the vertex-packing formula of Csiszár, Körner, Lovász, Marton and Simonyi
(`CKLMSPacking`, a cited input) we prove
* `H(G, u) ≥ log₂(|V|/α(G))` for every graph (Jensen's inequality), and
* `H(G, u) = log₂(|V|/α(G))` for every vertex-transitive graph (uniform law on the
  maximum independent sets).
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (CKLMSPacking packingWeight packingCost VertexTransitive)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent sets of `G`, carrying the same (classical) `Fintype` instance as the
packing laws in `CKLMSPacking`. -/
def ISets (G : SimpleGraph V) : Type _ := {s : Finset V // IsIndepSet G s}

noncomputable instance (G : SimpleGraph V) : Fintype (ISets G) :=
  @Subtype.fintype (Finset V) (IsIndepSet G) (fun _ => Classical.propDecidable _) Finset.fintype

/-- The underlying vertex set of an independent set. -/
def ISets.set {G : SimpleGraph V} (s : ISets G) : Finset V := Subtype.val s

theorem ISets.indep {G : SimpleGraph V} (s : ISets G) : IsIndepSet G s.set := Subtype.prop s

theorem shannonEntropy_uniform [Nonempty V] :
    shannonEntropy (ProbDist.uniform : ProbDist V) = log2 (Fintype.card V) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold shannonEntropy negPLogP
  simp only [ProbDist.uniform]
  have h1 : ¬ (1 : ℝ) / Fintype.card V ≤ 0 := not_le.mpr (by positivity)
  simp only [h1, if_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold log2
  rw [one_div, Real.log_inv]
  field_simp

theorem packingWeight_eq {G : SimpleGraph V} (Q : ProbDist (ISets G)) (v : V) :
    packingWeight Q v = ∑ s : ISets G, if v ∈ s.set then Q.pmf s else 0 := by
  unfold packingWeight
  rw [Finset.sum_filter]
  rfl

theorem sum_packingWeight {G : SimpleGraph V} (Q : ProbDist (ISets G)) :
    ∑ v, packingWeight Q v = ∑ s, Q.pmf s * (s.set.card : ℝ) := by
  unfold packingWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl

theorem sum_packingWeight_le {G : SimpleGraph V} (Q : ProbDist (ISets G)) :
    ∑ v, packingWeight Q v ≤ indepNumber G := by
  rw [sum_packingWeight]
  calc ∑ s, Q.pmf s * (s.set.card : ℝ) ≤ ∑ s, Q.pmf s * (indepNumber G : ℝ) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_le_indepNumber s.indep) (Q.nonneg s)
    _ = indepNumber G := by rw [← Finset.sum_mul, Q.sum_one, one_mul]

/-- Jensen lower bound on every packing cost under the uniform law. -/
theorem log2_card_div_le_packingCost [Nonempty V] {G : SimpleGraph V}
    (Q : ProbDist (ISets G)) (hpos : ∀ v, 0 < packingWeight Q v) :
    log2 ((Fintype.card V : ℝ) / indepNumber G) ≤ packingCost ProbDist.uniform Q := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card V : ℝ)
  have hα : (0 : ℝ) < indepNumber G := by exact_mod_cast one_le_indepNumber G
  set a := packingWeight Q
  have hjensen : ∑ v, (1 / N) * Real.log (a v) ≤ Real.log (∑ v, (1 / N) * a v) := by
    have hc := (strictConcaveOn_log_Ioi).concaveOn
    exact hc.le_map_sum (t := Finset.univ) (w := fun _ => 1 / N) (p := a)
      (fun _ _ => by positivity) (by simp [Finset.card_univ, N])
      (fun v _ => hpos v)
  have hsum : ∑ v, (1 / N) * a v ≤ indepNumber G / N := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (sum_packingWeight_le Q) hN.le
  have hmeanpos : 0 < ∑ v, (1 / N) * a v := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (by have := hpos v; positivity)
      (Finset.single_le_sum (f := fun v => (1 / N) * a v)
        (fun w _ => by have := hpos w; positivity) (Finset.mem_univ v))
  have hlog := Real.log_le_log hmeanpos hsum
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcost : packingCost ProbDist.uniform Q = -(∑ v, (1 / N) * Real.log (a v)) / Real.log 2 := by
    unfold packingCost
    simp only [ProbDist.uniform, log2]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hcost]
  unfold log2
  rw [div_le_div_iff_of_pos_right hl2, Real.log_div hN.ne' hα.ne']
  rw [Real.log_div hα.ne' hN.ne'] at hlog
  linarith

/-- **Proposition 1(4), entropy part.** `H(G, u) ≥ log₂(|V|/α(G))`. -/
theorem log2_card_div_le_kornerGraphEntropy [Nonempty V] (hP : CKLMSPacking V)
    (G : SimpleGraph V) :
    log2 ((Fintype.card V : ℝ) / indepNumber G) ≤ kornerGraphEntropy G ProbDist.uniform := by
  obtain ⟨⟨Q, hQ, hval⟩, -⟩ := hP G ProbDist.uniform
  rw [hval]
  refine log2_card_div_le_packingCost Q fun v => hQ v ?_
  simp only [ProbDist.uniform]; have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  positivity

section Transitive

open Classical in
/-- The maximum independent sets of `G`, as packing atoms. -/
noncomputable def maxSets (G : SimpleGraph V) : Finset (ISets G) :=
  Finset.univ.filter fun s => s.set.card = indepNumber G

theorem mem_maxSets {G : SimpleGraph V} {s : ISets G} :
    s ∈ maxSets G ↔ s.set.card = indepNumber G := by
  classical
  unfold maxSets; simp

theorem maxSets_nonempty (G : SimpleGraph V) : (maxSets G).Nonempty := by
  obtain ⟨S, hS, hc⟩ := exists_indepSet_card_eq_indepNumber G
  exact ⟨⟨S, hS⟩, mem_maxSets.2 hc⟩

omit [Fintype V] [DecidableEq V] in
theorem isIndepSet_map {G : SimpleGraph V} (e : G ≃g G) {S : Finset V} (hS : IsIndepSet G S) :
    IsIndepSet G (S.map e.toEquiv.toEmbedding) := by
  intro u hu w hw hadj
  simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hu hw
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨w', hw', rfl⟩ := hw
  exact hS u' hu' w' hw' (e.map_adj_iff.mp hadj)

/-- Image of an independent set under an automorphism. -/
def ISets.mapIso {G : SimpleGraph V} (e : G ≃g G) (s : ISets G) : ISets G :=
  ⟨s.set.map e.toEquiv.toEmbedding, isIndepSet_map e s.indep⟩

theorem ISets.mapIso_set {G : SimpleGraph V} (e : G ≃g G) (s : ISets G) :
    (s.mapIso e).set = s.set.map e.toEquiv.toEmbedding := rfl

theorem card_maxSets_mem_le {G : SimpleGraph V} (e : G ≃g G) (v : V) :
    ((maxSets G).filter (fun s => v ∈ s.set)).card ≤
      ((maxSets G).filter (fun s => e v ∈ s.set)).card := by
  classical
  refine Finset.card_le_card_of_injOn (ISets.mapIso e) ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_maxSets, ISets.mapIso_set,
      Finset.card_map] at hs ⊢
    refine ⟨hs.1, ?_⟩
    exact Finset.mem_map_of_mem _ hs.2
  · intro s _ t _ h
    have h' : s.set = t.set := Finset.map_injective _ (congrArg ISets.set h)
    exact Subtype.ext h'

theorem card_maxSets_mem_const {G : SimpleGraph V} (hG : VertexTransitive G) (v w : V) :
    ((maxSets G).filter (fun s => v ∈ s.set)).card =
      ((maxSets G).filter (fun s => w ∈ s.set)).card := by
  obtain ⟨e, he⟩ := hG v w
  apply le_antisymm
  · have := card_maxSets_mem_le e v; rwa [he] at this
  · have := card_maxSets_mem_le e.symm w
    rwa [show e.symm w = v by rw [← he]; simp] at this

open Classical in
/-- The uniform law on the maximum independent sets. -/
noncomputable def maxIndepLaw (G : SimpleGraph V) : ProbDist (ISets G) where
  pmf s := if s ∈ maxSets G then 1 / ((maxSets G).card : ℝ) else 0
  nonneg s := by split_ifs <;> positivity
  sum_one := by
    have hpos : (0 : ℝ) < (maxSets G).card := by
      exact_mod_cast (maxSets_nonempty G).card_pos
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

theorem packingWeight_maxIndepLaw (G : SimpleGraph V) (v : V) :
    packingWeight (maxIndepLaw G) v =
      ((maxSets G).filter (fun s => v ∈ s.set)).card / ((maxSets G).card : ℝ) := by
  classical
  rw [packingWeight_eq]
  unfold maxIndepLaw
  simp only
  rw [show (∑ s : ISets G, if v ∈ s.set then (if s ∈ maxSets G then
      1 / ((maxSets G).card : ℝ) else 0) else 0) =
      ∑ s ∈ (maxSets G).filter (fun s => v ∈ s.set), 1 / ((maxSets G).card : ℝ) by
    rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s => s ∈ maxSets G)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ x ∈ Finset.univ.filter (fun s => s ∉ maxSets G),
        (if v ∈ x.set then (if x ∈ maxSets G then 1 / ((maxSets G).card : ℝ) else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [Finset.mem_filter] at hx; simp [hx.2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [hx]]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

theorem packingWeight_maxIndepLaw_of_transitive [Nonempty V] {G : SimpleGraph V}
    (hG : VertexTransitive G) (v : V) :
    packingWeight (maxIndepLaw G) v = (indepNumber G : ℝ) / Fintype.card V := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (maxSets G).card := by
    exact_mod_cast (maxSets_nonempty G).card_pos
  set c : ℝ := (((maxSets G).filter (fun s => v ∈ s.set)).card : ℝ)
  have hsum : ∑ w, (((maxSets G).filter (fun s => w ∈ s.set)).card : ℝ) =
      (indepNumber G : ℝ) * (maxSets G).card := by
    have h1 : ∀ w, (((maxSets G).filter (fun s => w ∈ s.set)).card : ℝ) =
        ∑ s ∈ maxSets G, if w ∈ s.set then (1 : ℝ) else 0 := by
      intro w; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ s ∈ maxSets G, (∑ w, if w ∈ s.set then (1 : ℝ) else 0) = indepNumber G := by
      intro s hs
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        mem_maxSets.1 hs]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hconst : ∀ w, (((maxSets G).filter (fun s => w ∈ s.set)).card : ℝ) = c := fun w => by
    rw [card_maxSets_mem_const hG w v]
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [packingWeight_maxIndepLaw]
  field_simp
  linarith

/-- **Proposition 1(4), equality case.** For a vertex-transitive graph,
`H(G, u) = log₂(|V|/α(G))`. -/
theorem kornerGraphEntropy_uniform_of_transitive [Nonempty V] (hP : CKLMSPacking V)
    {G : SimpleGraph V} (hG : VertexTransitive G) :
    kornerGraphEntropy G ProbDist.uniform = log2 ((Fintype.card V : ℝ) / indepNumber G) := by
  apply le_antisymm _ (log2_card_div_le_kornerGraphEntropy hP G)
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) < indepNumber G := by exact_mod_cast one_le_indepNumber G
  have hw := packingWeight_maxIndepLaw_of_transitive hG
  have hle := (hP G ProbDist.uniform).2
    ⟨maxIndepLaw G, fun v _ => by rw [hw]; positivity, rfl⟩
  refine hle.trans_eq ?_
  unfold packingCost
  simp only [hw, ProbDist.uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold log2
  rw [Real.log_div hN.ne' hα.ne', Real.log_div hα.ne' hN.ne']
  field_simp
  ring

end Transitive

section Identity

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

theorem splittingDeficit_eq (hS : SimonyiImperfectionIdentity) (G : SimpleGraph V) :
    splittingDeficit G = log2 (impRatio G) := by
  obtain ⟨hle, P, hP⟩ := hS V G
  apply IsGreatest.csSup_eq
  exact ⟨⟨P, hP⟩, by rintro t ⟨Q, rfl⟩; exact hle Q⟩

theorem deficitAt_le_splittingDeficit (hS : SimonyiImperfectionIdentity) (G : SimpleGraph V)
    (P : ProbDist V) : deficitAt G P ≤ splittingDeficit G := by
  rw [splittingDeficit_eq hS]; exact (hS V G).1 P

theorem rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  have : log2 x = Real.logb 2 x := rfl
  rw [this, Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- `2^{Δ(G)} = imp(G)` (Proposition 1(2)). -/
theorem two_rpow_splittingDeficit (hS : SimonyiImperfectionIdentity) (G : SimpleGraph V) :
    (2 : ℝ) ^ splittingDeficit G = impRatio G := by
  rw [splittingDeficit_eq hS, rpow_log2 (impRatio_pos G)]

/-- `Δ(G) = Δ(Ḡ)` (Proposition 1(2)). -/
theorem splittingDeficit_compl (hS : SimonyiImperfectionIdentity) (G : SimpleGraph V) :
    splittingDeficit Gᶜ = splittingDeficit G := by
  rw [splittingDeficit_eq hS, splittingDeficit_eq hS, impRatio_compl]

theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

/-- **Proposition 1(3).** Induced subgraphs have no larger splitting deficit. -/
theorem splittingDeficit_le_of_embedding (hS : SimonyiImperfectionIdentity)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] {H : SimpleGraph W}
    {G : SimpleGraph V} (e : InducedEmbedding H G) :
    splittingDeficit H ≤ splittingDeficit G := by
  rw [splittingDeficit_eq hS, splittingDeficit_eq hS]
  exact log2_le_log2 (impRatio_pos H) (impRatio_le_of_embedding e)

end Identity

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
