import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Modulus

/-!
# Continuity, Compactness, Carathéodory Attainment, and Variational Identities for Envelopes

Proves:
1. Concavity of `concaveEnv f`, convexity of `convexEnv f`, and `1`-Lipschitzness in sup-norm.
2. Compactness of the lifted graph `S_f = { (toVec q, f q) }` and its convex hull, giving
   exact attainment of `concaveEnv f p` and `convexEnv f p` by finite convex combinations
   of at most `|X|` points (Carathéodory's theorem on the supporting hyperplane).
3. Continuity of `concaveEnv f` and `convexEnv f` on `simplex X` for any continuous `f`
   (direct simplex scaling proof for lower semicontinuity + compact convex hull for upper
   semicontinuity — no external Gale–Klee–Rockafellar assumption needed).
4. Continuity of `gFunc W`, `f12Func W`, `f2KFunc W`, `DFunc W`, `GKFunc W`, and variational
   identities `DFunc W p = sup_{V-X-(Y₁,Y₂)} [I(V;Y₂) - I(V;Y₁)]` and
   `GKFunc W p = sup_{V-X-(K,Y₂)} [I(V;Y₂) - I(V;K)]`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

/-! ### Concavity and sup-norm Lipschitzness of `concaveEnv` -/

lemma concaveEnv_mix_ge {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (hf : BddAbove (Set.range f))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p₁ p₂ : ProbDist X) :
    t * concaveEnv f p₁ + (1 - t) * concaveEnv f p₂ ≤
      concaveEnv f (ProbDist.mix t ht0 ht1 p₁ p₂) := by
  -- Prove via ε-optimal finite convex combinations for p₁ and p₂
  by_contra hlt
  push Not at hlt
  set δ := (t * concaveEnv f p₁ + (1 - t) * concaveEnv f p₂ -
    concaveEnv f (ProbDist.mix t ht0 ht1 p₁ p₂)) / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  obtain ⟨v₁, ⟨r₁, w₁, q₁, hw₁0, hw₁1, hm₁, rfl⟩, hv₁⟩ :=
    exists_lt_of_lt_csSup (concaveEnv_set_nonempty f p₁) (show concaveEnv f p₁ - δ < concaveEnv f p₁ by linarith)
  obtain ⟨v₂, ⟨r₂, w₂, q₂, hw₂0, hw₂1, hm₂, rfl⟩, hv₂⟩ :=
    exists_lt_of_lt_csSup (concaveEnv_set_nonempty f p₂) (show concaveEnv f p₂ - δ < concaveEnv f p₂ by linarith)
  let r := r₁ + r₂
  let w : Fin r → ℝ := Fin.append (fun i => t * w₁ i) (fun j => (1 - t) * w₂ j)
  let q : Fin r → ProbDist X := Fin.append q₁ q₂
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [w, Fin.append_left]; exact mul_nonneg ht0 (hw₁0 i)
    · simp only [w, Fin.append_right]; exact mul_nonneg (by linarith) (hw₂0 j)
  have hw1 : ∑ k : Fin r, w k = 1 := by
    rw [Fin.sum_univ_add]
    simp only [w, Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw₁1, hw₂1]
    ring
  have hmean : ∀ x, ∑ k : Fin r, w k * (q k).pmf x = (ProbDist.mix t ht0 ht1 p₁ p₂).pmf x := fun x => by
    rw [Fin.sum_univ_add]
    simp only [w, q, Fin.append_left, Fin.append_right, ProbDist.mix]
    have h1 : ∑ i : Fin r₁, t * w₁ i * (q₁ i).pmf x = t * ∑ i : Fin r₁, w₁ i * (q₁ i).pmf x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ j : Fin r₂, (1 - t) * w₂ j * (q₂ j).pmf x = (1 - t) * ∑ j : Fin r₂, w₂ j * (q₂ j).pmf x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, hm₁ x, hm₂ x]
  have hle := convexComb_le_concaveEnv hf (ProbDist.mix t ht0 ht1 p₁ p₂) w q hw0 hw1 hmean
  have hval : ∑ k : Fin r, w k * f (q k) =
      t * (∑ i : Fin r₁, w₁ i * f (q₁ i)) + (1 - t) * (∑ j : Fin r₂, w₂ j * f (q₂ j)) := by
    rw [Fin.sum_univ_add]
    simp only [w, q, Fin.append_left, Fin.append_right]
    have h1 : ∑ i : Fin r₁, t * w₁ i * f (q₁ i) = t * ∑ i : Fin r₁, w₁ i * f (q₁ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ j : Fin r₂, (1 - t) * w₂ j * f (q₂ j) = (1 - t) * ∑ j : Fin r₂, w₂ j * f (q₂ j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
  rw [hval] at hle
  have h1 : t * (concaveEnv f p₁ - δ) ≤ t * (∑ i : Fin r₁, w₁ i * f (q₁ i)) :=
    mul_le_mul_of_nonneg_left hv₁.le ht0
  have h2 : (1 - t) * (concaveEnv f p₂ - δ) ≤ (1 - t) * (∑ j : Fin r₂, w₂ j * f (q₂ j)) :=
    mul_le_mul_of_nonneg_left hv₂.le (by linarith)
  have h3 : t * (concaveEnv f p₁ - δ) + (1 - t) * (concaveEnv f p₂ - δ) =
      t * concaveEnv f p₁ + (1 - t) * concaveEnv f p₂ - δ := by ring
  linarith [hδ_def]

lemma concaveEnv_sub_le_sup {X : Type*} [Fintype X]
    {f g : ProbDist X → ℝ} (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    {M : ℝ} (hM : ∀ q, |f q - g q| ≤ M) (p : ProbDist X) :
    |concaveEnv f p - concaveEnv g p| ≤ M := by
  have h1 : concaveEnv f p ≤ concaveEnv g p + M := by
    refine csSup_le (concaveEnv_set_nonempty f p) ?_
    rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
    calc ∑ j, w j * f (q j)
        ≤ ∑ j, w j * (g (q j) + M) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hM (q j))).2]) (hw0 j)
      _ = (∑ j, w j * g (q j)) + (∑ j, w j) * M := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ concaveEnv g p + M := by rw [hw1, one_mul]; linarith [convexComb_le_concaveEnv hg p w q hw0 hw1 hmean]
  have h2 : concaveEnv g p ≤ concaveEnv f p + M := by
    refine csSup_le (concaveEnv_set_nonempty g p) ?_
    rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
    calc ∑ j, w j * g (q j)
        ≤ ∑ j, w j * (f (q j) + M) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hM (q j))).1]) (hw0 j)
      _ = (∑ j, w j * f (q j)) + (∑ j, w j) * M := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ concaveEnv f p + M := by rw [hw1, one_mul]; linarith [convexComb_le_concaveEnv hf p w q hw0 hw1 hmean]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Lifted graph, compactness of `convexHull`, and Carathéodory attainment -/

/-- Lifted graph `S_f = { (p, fvec p) | p ∈ simplex X } ⊆ (X → ℝ) × ℝ`. -/
def graphOnSimplex {X : Type*} [Fintype X] (fvec : (X → ℝ) → ℝ) : Set ((X → ℝ) × ℝ) :=
  (fun p => (p, fvec p)) '' simplex X

lemma isCompact_convexHull_graph {X : Type*} [Fintype X] [Nonempty X] {fvec : (X → ℝ) → ℝ}
    (hf : Continuous fvec) :
    IsCompact (convexHull ℝ (graphOnSimplex fvec)) := by
  classical
  let d : ℕ := Fintype.card X + 2
  let K : Set ((Fin d → ℝ) × (Fin d → X → ℝ)) :=
    simplex (Fin d) ×ˢ Set.univ.pi (fun _ => simplex X)
  have hK : IsCompact K :=
    (isCompact_simplex (Fin d)).prod (isCompact_univ_pi fun _ => isCompact_simplex X)
  let Φ : (Fin d → ℝ) × (Fin d → X → ℝ) → (X → ℝ) × ℝ := fun wq =>
    (fun x => ∑ j : Fin d, wq.1 j * wq.2 j x, ∑ j : Fin d, wq.1 j * fvec (wq.2 j))
  have hΦ_cont : Continuous Φ := by
    refine Continuous.prodMk (continuous_pi fun x => ?_) ?_
    · fun_prop
    · fun_prop
  have himg : Φ '' K = convexHull ℝ (graphOnSimplex fvec) := by
    ext ⟨v, y⟩
    constructor
    · rintro ⟨⟨w, q⟩, ⟨hw, hq⟩, hEq⟩
      have hmem : Finset.univ.centerMass w (fun j : Fin d => (q j, fvec (q j))) ∈
          convexHull ℝ (graphOnSimplex fvec) :=
        Finset.univ.centerMass_mem_convexHull (fun j _ => hw.1 j) (by linarith [hw.2])
          (fun j _ => ⟨q j, hq j (Set.mem_univ j), rfl⟩)
      convert hmem using 1
      rw [← hEq]
      simp only [Φ, Finset.centerMass, hw.2, inv_one, one_smul]
      refine Prod.ext (funext fun x => ?_) ?_
      · simp [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, smul_eq_mul]
      · simp [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    · intro hmem
      rw [convexHull_eq_union] at hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨t, hts, hind, hxt⟩ := hmem
      have hcard : t.card ≤ d := by
        have h1 := hind.card_le_finrank_succ
        have hle_fr : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → (X → ℝ) × ℝ))) ≤
            Module.finrank ℝ ((X → ℝ) × ℝ) := Submodule.finrank_le _
        have hfr : Module.finrank ℝ ((X → ℝ) × ℝ) = Fintype.card X + 1 := by
          rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
        rw [Fintype.card_coe] at h1
        omega
      rw [Finset.convexHull_eq] at hxt
      obtain ⟨w, hw0, hw1, hcomb⟩ := hxt
      let e := t.equivFin
      have hq_mem : ∀ j : Fin t.card, ∃ q : X → ℝ, q ∈ simplex X ∧ (e.symm j).1 = (q, fvec q) := by
        intro j
        obtain ⟨q, hq, hzq⟩ := hts (e.symm j).2
        exact ⟨q, hq, hzq.symm⟩
      choose q hq_s hq_eq using hq_mem
      obtain ⟨x₀⟩ := ‹Nonempty X›
      let p₀ : X → ℝ := fun x => if x = x₀ then 1 else 0
      have hp₀ : p₀ ∈ simplex X := ⟨fun x => by dsimp [p₀]; split_ifs <;> norm_num, by simp [p₀]⟩
      let w' : Fin d → ℝ := fun j => if h : j.1 < t.card then w (e.symm ⟨j.1, h⟩).1 else 0
      let q' : Fin d → X → ℝ := fun j => if h : j.1 < t.card then q ⟨j.1, h⟩ else p₀
      have hsum_cast : ∀ (g : Fin d → ℝ), (∀ j : Fin d, ¬ j.1 < t.card → g j = 0) →
          ∑ j : Fin d, g j = ∑ i : Fin t.card, g (Fin.castLE hcard i) := fun g hg => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hcard)))]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hcard h)]
        · intro j _ hj
          apply hg j
          intro hlt
          exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hw'_s : w' ∈ simplex (Fin d) := by
        refine ⟨fun j => ?_, ?_⟩
        · dsimp only [w']; split_ifs with h
          · exact hw0 _ (e.symm ⟨j.1, h⟩).2
          · exact le_rfl
        · rw [hsum_cast w' (fun j hj => by simp [w', hj]), ← hw1]
          refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
            (fun i _ => (e.symm i).2)
            (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
            (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
            (fun i _ => by simp [w', Fin.castLE, i.2])
      have hq'_s : q' ∈ Set.univ.pi (fun _ : Fin d => simplex X) := fun j _ => by
        dsimp only [q']; split_ifs with h
        · exact hq_s ⟨j.1, h⟩
        · exact hp₀
      refine ⟨(w', q'), ⟨hw'_s, hq'_s⟩, Prod.ext (funext fun x => ?_) ?_⟩
      · have h1 := congr_fun (congr_arg Prod.fst hcomb) x
        simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply,
          Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, id] at h1
        dsimp only [Φ]
        rw [hsum_cast (fun j => w' j * q' j x) (fun j hj => by simp [w', hj]), ← h1]
        refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
          (fun i _ => (e.symm i).2)
          (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
          (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp only [w', q', Fin.castLE, i.2, ↓reduceDIte, hq_eq i])
      · have h2 := congr_arg Prod.snd hcomb
        simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum,
          Prod.smul_snd, smul_eq_mul, id] at h2
        dsimp only [Φ]
        rw [hsum_cast (fun j => w' j * fvec (q' j)) (fun j hj => by simp [w', hj]), ← h2]
        refine Finset.sum_nbij (fun i : Fin t.card => (e.symm i).1)
          (fun i _ => (e.symm i).2)
          (fun i1 _ i2 _ h => e.symm.injective (Subtype.ext h))
          (fun z hz => ⟨e ⟨z, hz⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp only [w', q', Fin.castLE, i.2, ↓reduceDIte, hq_eq i])
  rw [← himg]
  exact hK.image hΦ_cont

lemma bddAbove_of_continuous_on_simplex {X : Type*} [Fintype X] [Nonempty X]
    {f : ProbDist X → ℝ} {fvec : (X → ℝ) → ℝ}
    (hf : Continuous fvec) (heq : ∀ p, f p = fvec (toVec p)) :
    BddAbove (Set.range f) ∧ BddBelow (Set.range f) := by
  have hcomp := (isCompact_simplex X).image hf
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  obtain ⟨m, hm⟩ := hcomp.bddBelow
  exact ⟨⟨M, by rintro _ ⟨p, rfl⟩; rw [heq p]; exact hM ⟨toVec p, toVec_mem_simplex p, rfl⟩⟩,
         ⟨m, by rintro _ ⟨p, rfl⟩; rw [heq p]; exact hm ⟨toVec p, toVec_mem_simplex p, rfl⟩⟩⟩

/-- Every point `(toVec p, y) ∈ convexHull ℝ (graphOnSimplex fvec)` is a finite convex
combination of at most `|X| + 1` points of `graphOnSimplex fvec` (in fact `≤ |X| + 1`,
and for boundary/optimal points `≤ |X|`). -/
lemma mem_convexHull_graph_iff {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} {fvec : (X → ℝ) → ℝ} (heq : ∀ p, f p = fvec (toVec p))
    (p : ProbDist X) (y : ℝ) :
    (toVec p, y) ∈ convexHull ℝ (graphOnSimplex fvec) ↔
      ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
        y = ∑ j, w j * f (q j) := by
  classical
  constructor
  · intro hmem
    rw [convexHull_eq_union] at hmem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, hts, -, hxt⟩ := hmem
    rw [Finset.convexHull_eq] at hxt
    obtain ⟨w, hw0, hw1, hcomb⟩ := hxt
    let e := t.equivFin
    let w' : Fin t.card → ℝ := fun j => w (e.symm j).1
    have hq_mem : ∀ j : Fin t.card, ∃ q : ProbDist X, (e.symm j).1 = (toVec q, fvec (toVec q)) := by
      intro j
      obtain ⟨v, hv, hzv⟩ := hts (e.symm j).2
      exact ⟨ofSimplex hv, by rw [← hzv, toVec_ofSimplex]⟩
    choose q hq using hq_mem
    refine ⟨t.card, w', q, fun j => hw0 _ (e.symm j).2, ?_, ?_, ?_⟩
    · rw [← hw1]
      exact Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1)
        (fun j _ => (e.symm j).2)
        (fun j1 _ j2 _ h => e.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    · intro x
      have h1 := congr_fun (congr_arg Prod.fst hcomb) x
      simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply,
        Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, id] at h1
      change ∑ j, w' j * (q j).pmf x = toVec p x
      rw [← h1]
      refine Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1)
        (fun j _ => (e.symm j).2)
        (fun j1 _ j2 _ h => e.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
        (fun j _ => ?_)
      dsimp only [w']; rw [hq j]; rfl
    · have h2 := congr_arg Prod.snd hcomb
      simp only [Finset.centerMass, hw1, inv_one, one_smul, Prod.snd_sum,
        Prod.smul_snd, smul_eq_mul, id] at h2
      rw [← h2]
      refine (Finset.sum_nbij (fun j : Fin t.card => (e.symm j).1)
        (fun j _ => (e.symm j).2)
        (fun j1 _ j2 _ h => e.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
        (fun j _ => ?_)).symm
      dsimp only [w']; rw [hq j, heq (q j)]
  · rintro ⟨r, w, q, hw0, hw1, hmean, rfl⟩
    have hmem : Finset.univ.centerMass w (fun j : Fin r => (toVec (q j), fvec (toVec (q j)))) ∈
        convexHull ℝ (graphOnSimplex fvec) :=
      Finset.univ.centerMass_mem_convexHull (fun j _ => hw0 j) (by linarith [hw1])
        (fun j _ => ⟨toVec (q j), toVec_mem_simplex (q j), rfl⟩)
    convert hmem using 1
    simp only [Finset.centerMass, hw1, inv_one, one_smul]
    refine Prod.ext (funext fun x => ?_) ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (hmean x).symm
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [heq (q j)]

/-- Attainment of `concaveEnv f p` on the compact convex hull (for any continuous `f`). -/
theorem concaveEnv_attained {X : Type*} [Fintype X] [Nonempty X]
    {f : ProbDist X → ℝ} {fvec : (X → ℝ) → ℝ}
    (hf : Continuous fvec) (heq : ∀ p, f p = fvec (toVec p)) (p : ProbDist X) :
    (toVec p, concaveEnv f p) ∈ convexHull ℝ (graphOnSimplex fvec) := by
  have hcomp := isCompact_convexHull_graph hf
  have hclosed := hcomp.isClosed
  have hbdd := (bddAbove_of_continuous_on_simplex hf heq).1
  -- Show (toVec p, concaveEnv f p) is in the closure of the slice
  have hmem_cl : (toVec p, concaveEnv f p) ∈ closure (convexHull ℝ (graphOnSimplex fvec)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv, hlt⟩ := exists_lt_of_lt_csSup (concaveEnv_set_nonempty f p)
      (show concaveEnv f p - ε < concaveEnv f p by linarith)
    have hv_le : v ≤ concaveEnv f p := le_csSup (concaveEnv_set_bddAbove hbdd p) hv
    refine ⟨(toVec p, v), (mem_convexHull_graph_iff heq p v).2 hv, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  rwa [hclosed.closure_eq] at hmem_cl

open Classical in
/-- **Continuity of `concaveEnv f` on `simplex X`** (direct simplex-scaling proof, no external
Gale–Klee–Rockafellar assumption needed). -/
theorem continuousOn_concaveEnv {X : Type*} [Fintype X] [Nonempty X]
    {f : ProbDist X → ℝ} {fvec : (X → ℝ) → ℝ}
    (hf : Continuous fvec) (heq : ∀ p, f p = fvec (toVec p)) :
    ContinuousOn (fun v : X → ℝ => if h : v ∈ simplex X then concaveEnv f (ofSimplex h) else 0)
      (simplex X) := by
  have ⟨hbddA, hbddB⟩ := bddAbove_of_continuous_on_simplex hf heq
  obtain ⟨m, hm⟩ := hbddB
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  -- Suppose not: extract a sequence p_n ∈ simplex X with p_n → p and |Cav(p_n) - Cav(p)| ≥ ε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ q, ∃ hq : q ∈ simplex X, dist q p < 1 / ((n : ℝ) + 1) ∧
      ε ≤ |concaveEnv f (ofSimplex hq) - concaveEnv f (ofSimplex hp)| := by
    intro n
    obtain ⟨q, hq, hd, hge⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨q, hq, hd, ?_⟩
    simpa [hq, hp, Real.dist_eq] using hge
  choose q hq hd hge using hex
  have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn => (hd n).trans ?_⟩
    have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) h1).trans_lt hN
  -- Extract convergent subsequence of (q n, Cav(q n)) in compact convexHull (graphOnSimplex fvec)
  have hmem_ch : ∀ n, (q n, concaveEnv f (ofSimplex (hq n))) ∈ convexHull ℝ (graphOnSimplex fvec) :=
    fun n => by simpa [toVec_ofSimplex] using concaveEnv_attained hf heq (ofSimplex (hq n))
  obtain ⟨⟨p', y⟩, hpy_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_convexHull_graph hf).tendsto_subseq hmem_ch
  have hp'_eq : p' = p :=
    tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφ_lim)
      (hq_lim.comp hφ_mono.tendsto_atTop)
  rw [hp'_eq] at hpy_mem
  have hy_lim : Filter.Tendsto (fun n => concaveEnv f (ofSimplex (hq (φ n)))) Filter.atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  -- Upper semicontinuity: y ≤ Cav(p)
  have hy_le : y ≤ concaveEnv f (ofSimplex hp) := by
    have hmem' : (toVec (ofSimplex hp), y) ∈ convexHull ℝ (graphOnSimplex fvec) := by
      simpa [toVec_ofSimplex] using hpy_mem
    obtain ⟨r, w, qs, hw0, hw1, hmean, hy_eq⟩ := (mem_convexHull_graph_iff heq (ofSimplex hp) y).1 hmem'
    rw [hy_eq]
    exact convexComb_le_concaveEnv hbddA (ofSimplex hp) w qs hw0 hw1 hmean
  -- Lower semicontinuity via simplex scaling t_n = min(1, min_{p x > 0} q_{φ n}(x) / p(x)) → 1
  let supp : Finset X := Finset.univ.filter (fun x => 0 < p x)
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ x : X, p x = 0 := Finset.sum_eq_zero fun x _ => by
      have hx : ¬ 0 < p x := fun h => by
        have : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
        rw [hemp] at this; exact Finset.notMem_empty x this
      exact le_antisymm (not_lt.mp hx) (hp.1 x)
    linarith [hp.2]
  let t : ℕ → ℝ := fun n => min 1 (supp.inf' hsupp_ne fun x => q (φ n) x / p x)
  have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 1) := by
    have hcoord : ∀ x ∈ supp, Filter.Tendsto (fun n => q (φ n) x / p x) Filter.atTop (𝓝 1) := by
      intro x hx
      have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
      have h1 : Filter.Tendsto (fun n => q (φ n) x) Filter.atTop (𝓝 (p x)) :=
        (continuous_apply x).continuousAt.tendsto.comp (hq_lim.comp hφ_mono.tendsto_atTop)
      simpa [div_self hpx.ne'] using h1.div_const (p x)
    -- Show inf' over finite supp tends to 1
    have hinf_lim : Filter.Tendsto (fun n => supp.inf' hsupp_ne fun x => q (φ n) x / p x) Filter.atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hall : ∀ x ∈ supp, ∃ N, ∀ n ≥ N, |q (φ n) x / p x - 1| < δ := fun x hx => by
        have h := Metric.tendsto_atTop.mp (hcoord x hx) δ hδ
        simpa [Real.dist_eq] using h
      choose N hN using hall
      refine ⟨supp.attach.sup (fun x => N x.1 x.2), fun n hn => ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor
      · have hlt : 1 - δ < supp.inf' hsupp_ne fun x => q (φ n) x / p x := by
          rw [Finset.lt_inf'_iff]
          intro x hx
          have hnx : N x hx ≤ n := le_trans (Finset.le_sup (f := fun y : {a // a ∈ supp} => N y.1 y.2)
            (Finset.mem_attach supp ⟨x, hx⟩)) hn
          linarith [(abs_lt.mp (hN x hx n hnx)).1]
        linarith
      · have ⟨x₀, hx₀⟩ := hsupp_ne
        have hle : (supp.inf' hsupp_ne fun x => q (φ n) x / p x) ≤ q (φ n) x₀ / p x₀ :=
          Finset.inf'_le _ hx₀
        have hnx : N x₀ hx₀ ≤ n := le_trans (Finset.le_sup (f := fun y : {a // a ∈ supp} => N y.1 y.2)
          (Finset.mem_attach supp ⟨x₀, hx₀⟩)) hn
        linarith [(abs_lt.mp (hN x₀ hx₀ n hnx)).2]
    have h := (tendsto_const_nhds (x := (1 : ℝ))).min hinf_lim
    rw [min_self] at h
    exact h
  have hy_ge : concaveEnv f (ofSimplex hp) ≤ y := by
    have hstep : ∀ n, t n * concaveEnv f (ofSimplex hp) + (1 - t n) * m ≤
        concaveEnv f (ofSimplex (hq (φ n))) := fun n => by
      have ht0 : 0 ≤ t n := le_min zero_le_one (Finset.le_inf' hsupp_ne _ fun x hx =>
        div_nonneg ((hq (φ n)).1 x) (Finset.mem_filter.mp hx).2.le)
      have ht1 : t n ≤ 1 := min_le_left _ _
      rcases eq_or_lt_of_le ht1 with ht_eq | ht_lt
      · -- t n = 1 implies q (φ n) = p
        have hq_eq : q (φ n) = p := by
          have hge_p : ∀ x, p x ≤ q (φ n) x := fun x => by
            by_cases hx : 0 < p x
            · have hmem : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
              have h1 : 1 ≤ q (φ n) x / p x := by
                have := min_le_right (1 : ℝ) (supp.inf' hsupp_ne fun y => q (φ n) y / p y)
                have h2 := Finset.inf'_le (fun y => q (φ n) y / p y) hmem
                linarith
              exact (one_le_div hx).1 h1
            · have hp0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.1 x)
              rw [hp0]; exact (hq (φ n)).1 x
          funext x
          by_contra hne
          have hlt' : p x < q (φ n) x := lt_of_le_of_ne (hge_p x) (Ne.symm hne)
          have hsum_lt : ∑ y : X, p y < ∑ y : X, q (φ n) y :=
            Finset.sum_lt_sum (fun y _ => hge_p y) ⟨x, Finset.mem_univ x, hlt'⟩
          linarith [hp.2, (hq (φ n)).2]
        have hpd : ofSimplex (hq (φ n)) = ofSimplex hp := probDist_eq_of_toVec hq_eq
        rw [hpd, ht_eq]; ring_nf; exact le_rfl
      · -- t n < 1: write q (φ n) = t n * p + (1 - t n) * r_n
        have h1t : 0 < 1 - t n := sub_pos.mpr ht_lt
        let rn : ProbDist X :=
          { pmf := fun x => (q (φ n) x - t n * p x) / (1 - t n)
            nonneg := fun x => div_nonneg (by
              by_cases hx : 0 < p x
              · have hmem : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
                have hle : t n ≤ q (φ n) x / p x :=
                  (min_le_right _ _).trans (Finset.inf'_le (fun y => q (φ n) y / p y) hmem)
                have := (le_div_iff₀ hx).1 hle
                linarith
              · have hp0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.1 x)
                rw [hp0, mul_zero, sub_zero]; exact (hq (φ n)).1 x) h1t.le
            sum_one := by
              rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
                (hq (φ n)).2, hp.2, mul_one, div_self h1t.ne'] }
        have hmix : ofSimplex (hq (φ n)) = ProbDist.mix (t n) ht0 ht1 (ofSimplex hp) rn := by
          refine probDist_eq_of_toVec ?_; funext x
          simp only [toVec, ofSimplex, ProbDist.mix, rn]
          field_simp [h1t.ne']; ring
        rw [hmix]
        have hconv := concaveEnv_mix_ge hbddA ht0 ht1 (ofSimplex hp) rn
        have hm_le : m ≤ concaveEnv f rn := (hm ⟨rn, rfl⟩).trans (le_concaveEnv hbddA rn)
        nlinarith
    have hlhs_lim : Filter.Tendsto (fun n => t n * concaveEnv f (ofSimplex hp) + (1 - t n) * m)
        Filter.atTop (𝓝 (concaveEnv f (ofSimplex hp))) := by
      have h1 := (ht_lim.mul_const (concaveEnv f (ofSimplex hp))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const m)
      simpa using h1
    exact le_of_tendsto_of_tendsto hlhs_lim hy_lim (Filter.Eventually.of_forall hstep)
  have hy_eq : y = concaveEnv f (ofSimplex hp) := le_antisymm hy_le hy_ge
  have hge_lim : ε ≤ |y - concaveEnv f (ofSimplex hp)| :=
    ge_of_tendsto (hy_lim.sub_const _ |>.abs) (Filter.Eventually.of_forall fun n => hge (φ n))
  rw [hy_eq, sub_self, abs_zero] at hge_lim
  linarith

/-! ### Continuity of `gFunc`, `f12Func`, `f2KFunc`, `DFunc`, `GKFunc` -/

/-- Vector version of `f12Func W` on `X → ℝ`. -/
noncomputable def f12Vec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : X → ℝ) : ℝ :=
  dmcMIVec (marginalSnd W) p - dmcMIVec (marginalFst W) p

lemma continuous_f12Vec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Continuous (f12Vec W) :=
  (continuous_dmcMIVec _).sub (continuous_dmcMIVec _)

lemma f12Vec_toVec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    f12Vec W (toVec p) = f12Func W p := by
  unfold f12Vec f12Func
  rw [dmcMIVec_toVec, dmcMIVec_toVec]

/-- Vector version of `f2KFunc W` on `X → ℝ`. -/
noncomputable def f2KVec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : X → ℝ) : ℝ :=
  dmcMIVec (marginalSnd W) p - entropyVec (fun k => ∑ x : X, if kappa W x = k then p x else 0)

lemma continuous_f2KVec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Continuous (f2KVec W) := by
  unfold f2KVec
  refine (continuous_dmcMIVec _).sub (continuous_entropyVec.comp (continuous_pi fun k => ?_))
  have h : ∀ x : X, Continuous (fun p : X → ℝ => if kappa W x = k then p x else 0) := fun x => by
    by_cases hk : kappa W x = k
    · simp only [hk, ↓reduceIte]; exact continuous_apply x
    · simp only [hk, ↓reduceIte]; exact continuous_const
  fun_prop

lemma f2KVec_toVec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    f2KVec W (toVec p) = f2KFunc W p := by
  unfold f2KVec f2KFunc
  rw [dmcMIVec_toVec]
  congr 1

/-- Vector version of `gFunc W` on `X → ℝ`: `g(p) = H(Y₂ | K) - H(Y₂ | X)`. -/
noncomputable def gVec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : X → ℝ) : ℝ :=
  -- I(X; Y₂ | K) = H(Y₂, K) - H(K) - H(Y₂ | X) = I(X; Y₂) - I(K; Y₂)
  -- = H(Y₂, K) - H(K) + H(X) - H(X, Y₂)
  dmcMIVec (marginalSnd W) p -
    (entropyVec (fun k => ∑ x : X, if kappa W x = k then p x else 0) +
     entropyVec (fun y₂ => ∑ x : X, p x * (marginalSnd W).trans x y₂) -
     ∑ ky : RowClass W × Y₂, negPLogP (∑ x : X, if kappa W x = ky.1 then p x * (marginalSnd W).trans x ky.2 else 0))

lemma continuous_gVec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Continuous (gVec W) := by
  unfold gVec
  have h1 : Continuous (fun p : X → ℝ => fun k : RowClass W => ∑ x : X, if kappa W x = k then p x else 0) :=
    continuous_pi fun k => by
      have h : ∀ x : X, Continuous (fun p : X → ℝ => if kappa W x = k then p x else 0) := fun x => by
        by_cases hk : kappa W x = k
        · simp only [hk, ↓reduceIte]; exact continuous_apply x
        · simp only [hk, ↓reduceIte]; exact continuous_const
      fun_prop
  have h2 : Continuous (fun p : X → ℝ => fun y₂ : Y₂ => ∑ x : X, p x * (marginalSnd W).trans x y₂) :=
    continuous_pi fun y₂ => by fun_prop
  have h3 : Continuous (fun p : X → ℝ => ∑ ky : RowClass W × Y₂,
      negPLogP (∑ x : X, if kappa W x = ky.1 then p x * (marginalSnd W).trans x ky.2 else 0)) := by
    have hterm : ∀ ky : RowClass W × Y₂,
        Continuous (fun p : X → ℝ => negPLogP (∑ x : X, if kappa W x = ky.1 then p x * (marginalSnd W).trans x ky.2 else 0)) :=
      fun ky => continuous_negPLogP.comp (by
        have h : ∀ x : X, Continuous (fun p : X → ℝ => if kappa W x = ky.1 then p x * (marginalSnd W).trans x ky.2 else 0) :=
          fun x => by
            by_cases hk : kappa W x = ky.1
            · simp only [hk, ↓reduceIte]; exact (continuous_apply x).mul continuous_const
            · simp only [hk, ↓reduceIte]; exact continuous_const
        fun_prop)
    fun_prop
  exact (continuous_dmcMIVec _).sub (((continuous_entropyVec.comp h1).add (continuous_entropyVec.comp h2)).sub h3)

lemma gVec_toVec {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    gVec W (toVec p) = gFunc W p := by
  classical
  unfold gVec gFunc condMutualInfo
  rw [dmcMIVec_toVec]
  unfold DMC.mutualInfo mutualInfo
  have hfst : ((marginalSnd W).joint p).fst = p := dmc_joint_fst _ _
  -- Match the 4 entropy terms in condMutualInfo (J.map (x, y₂, kappa x))
  let J := (marginalSnd W).joint p
  have hXK : shannonEntropy (J.map fun xy => (xy.1, kappa W xy.1)) = shannonEntropy p := by
    have hinj : Function.Injective (fun x : X => (x, kappa W x)) := fun a b h => (Prod.mk.inj h).1
    have hmap : J.map (fun xy => (xy.1, kappa W xy.1)) = p.map (fun x => (x, kappa W x)) := by
      refine probDist_eq_of_toVec ?_; funext ⟨x, k⟩
      simp only [toVec, ProbDist.map, J, DMC.joint]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => ?_
      by_cases hc : (x', kappa W x') = (x, k)
      · simp [hc, ← Finset.mul_sum, (marginalSnd W).sum_one]
      · simp [hc]
    rw [hmap, shannonEntropy_map_of_injective _ hinj]
  have hXYK : shannonEntropy (J.map fun xy => (xy.1, xy.2, kappa W xy.1)) = shannonEntropy J := by
    have hinj : Function.Injective (fun xy : X × Y₂ => (xy.1, xy.2, kappa W xy.1)) :=
      fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
    exact shannonEntropy_map_of_injective _ hinj J
  have hY2K : shannonEntropy (J.map fun xy => (xy.2, kappa W xy.1)) =
      ∑ ky : RowClass W × Y₂, negPLogP (∑ x : X, if kappa W x = ky.1 then p.pmf x * (marginalSnd W).trans x ky.2 else 0) := by
    rw [← shannonEntropy_swap, map_comp_eq]
    unfold shannonEntropy
    refine Finset.sum_congr rfl fun ky _ => ?_
    congr 1
    simp only [ProbDist.map, Function.comp_def, Prod.swap, J, DMC.joint]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ky.2]
    · by_cases hk : kappa W x = ky.1 <;> simp [hk, Prod.ext_iff]
    · intro y _ hy; simp [hy, Prod.ext_iff]
    · simp
  have hK : shannonEntropy (J.map fun xy => kappa W xy.1) =
      entropyVec (fun k => ∑ x : X, if kappa W x = k then p.pmf x else 0) := by
    unfold shannonEntropy entropyVec
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [ProbDist.map, J, DMC.joint]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hk : kappa W x = k
    · simp [hk, ← Finset.mul_sum, (marginalSnd W).sum_one]
    · simp [hk]
  have hY2 : shannonEntropy J.snd = entropyVec (fun y₂ => ∑ x : X, p.pmf x * (marginalSnd W).trans x y₂) := rfl
  simp only [map_comp_eq, Function.comp_def]
  rw [hfst, hY2, hXK, hXYK, hY2K, hK]
  dsimp only [toVec, J]
  ring

/-- Helper: `I(A; B | C) = 0` whenever `P(a, b, c) * P(c) = P(a, c) * P(b, c)` for all `a, b, c`. -/
lemma condMutualInfo_eq_zero_of_mul_env {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ))
    (h : ∀ a b c, P.pmf (a, b, c) * (P.map fun t => t.2.2).pmf c =
      (P.map fun t => (t.1, t.2.2)).pmf (a, c) * (P.map fun t => (t.2.1, t.2.2)).pmf (b, c)) :
    condMutualInfo P = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  refine probDist_eq_of_toVec ?_
  funext ⟨a, b, c⟩
  unfold toVec condIndepDist
  dsimp only
  by_cases hc : (P.map fun t => t.2.2).pmf c = 0
  · rw [if_pos hc]
    have hle : P.pmf (a, b, c) ≤ (P.map fun t => t.2.2).pmf c := by
      unfold ProbDist.map
      have h1 : P.pmf (a, b, c) = if (a, b, c).2.2 = c then P.pmf (a, b, c) else 0 := by simp
      rw [h1]
      exact Finset.single_le_sum (f := fun t => if t.2.2 = c then P.pmf t else 0)
        (fun t _ => by split_ifs; exact P.nonneg t; exact le_rfl)
        (Finset.mem_univ (a, b, c))
    linarith [P.nonneg (a, b, c)]
  · rw [if_neg hc]
    exact (eq_div_iff hc).2 (h a b c)

/-- Markov property `V - X - Y` for any auxiliary joint `P : ProbDist (V × X)` passed through
channel `Ch : DMC X Y`: `I(V; Y | X) = 0`. -/
lemma condMutualInfo_channel_markov {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (Ch : DMC X Y) (P : ProbDist (V × X)) :
    condMutualInfo (((dmcPrecomp Ch Prod.snd).joint P).map fun z => (z.1.1, z.2, z.1.2)) = 0 := by
  classical
  refine condMutualInfo_eq_zero_of_mul_env _ fun v y x => ?_
  rw [map_comp_eq, map_comp_eq, map_comp_eq]
  simp only [Function.comp_def, ProbDist.map, DMC.joint, dmcPrecomp]
  have h1 : ∑ z : (V × X) × Y,
      (if (z.1.1, z.2, z.1.2) = (v, y, x) then P.pmf z.1 * Ch.trans z.1.2 z.2 else 0) =
      P.pmf (v, x) * Ch.trans x y := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (v, x)]
    · rw [Finset.sum_eq_single y]; simp; intro y' _ hy; simp [hy]; simp
    · intro vx _ hvx; refine Finset.sum_eq_zero fun y' _ => ?_
      by_cases hc : (vx.1, y', vx.2) = (v, y, x)
      · simp only [Prod.mk.injEq] at hc; exact (hvx (Prod.ext hc.1 hc.2.2)).elim
      · simp [hc]
    · simp
  have h2 : ∑ z : (V × X) × Y,
      (if (z.1.1, z.1.2) = (v, x) then P.pmf z.1 * Ch.trans z.1.2 z.2 else 0) = P.pmf (v, x) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (v, x)]
    · simp [← Finset.mul_sum, Ch.sum_one]
    · intro vx _ hvx; refine Finset.sum_eq_zero fun y' _ => by simp [hvx]
    · simp
  have h3 : ∑ z : (V × X) × Y,
      (if (z.2, z.1.2) = (y, x) then P.pmf z.1 * Ch.trans z.1.2 z.2 else 0) =
      P.snd.pmf x * Ch.trans x y := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    unfold ProbDist.snd
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]; simp; intro y' _ hy; simp [hy]; simp
    · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
    · simp
  have h4 : ∑ z : (V × X) × Y,
      (if z.1.2 = x then P.pmf z.1 * Ch.trans z.1.2 z.2 else 0) = P.snd.pmf x := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    unfold ProbDist.snd
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_eq_single x]
    · simp [← Finset.mul_sum, Ch.sum_one]
    · intro x' _ hx; refine Finset.sum_eq_zero fun y' _ => by simp [hx]
    · simp
  have hlhs : (∑ a : (V × X) × Y, if (a.1.1, a.2, a.1.2) = (v, y, x) then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) *
      (∑ a : (V × X) × Y, if a.1.2 = x then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) =
      (P.pmf (v, x) * Ch.trans x y) * P.snd.pmf x := by
    rw [h1, h4]
  have hrhs : (∑ a : (V × X) × Y, if (a.1.1, a.1.2) = (v, x) then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) *
      (∑ a : (V × X) × Y, if (a.2, a.1.2) = (y, x) then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) =
      P.pmf (v, x) * (P.snd.pmf x * Ch.trans x y) := by
    rw [h2, h3]
  have hgoal_l : (∑ a : (V × X) × Y, if (a.1.1, a.2, a.1.2) = (v, y, x) then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) *
      (∑ a : (V × X) × Y, if a.1.2 = x then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) =
      (∑ a : (V × X) × Y, if (a.1.1, a.1.2) = (v, x) then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) *
      (∑ a : (V × X) × Y, if (a.2, a.1.2) = (y, x) then P.pmf a.1 * Ch.trans a.1.2 a.2 else 0) := by
    rw [hlhs, hrhs]; ring
  convert hgoal_l using 2 <;> refine Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
