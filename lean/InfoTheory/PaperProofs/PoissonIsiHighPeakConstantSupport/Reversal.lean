import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Info

/-! Time reversal, and the relation between the two boundary conditions. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

variable {l0 p0 p1 A : ℝ}

/-- Marginals of a product measure along an injection of the index set. -/
lemma pi_map_reindex {m n : ℕ} (μ : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    {e : Fin m → Fin n} (he : Function.Injective e) :
    (Measure.pi μ).map (fun y i => y (e i)) = Measure.pi fun i => μ (e i) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun (y : Fin n → ℕ) i => y (e i) := by fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  classical
  have hset : (fun (y : Fin n → ℕ) i => y (e i)) ⁻¹' (univ.pi s) =
      univ.pi fun j => if hj : ∃ i, e i = j then s hj.choose else univ := by
    ext y
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hy j
      split_ifs with hj
      · have := hy hj.choose; rwa [hj.choose_spec] at this
      · trivial
    · intro hy i
      have h2 := hy (e i)
      have hj : ∃ i', e i' = e i := ⟨i, rfl⟩
      rw [dif_pos hj, he hj.choose_spec] at h2
      exact h2
  rw [hset, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hj : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [Function.Embedding.coeFn_mk]
    rw [dif_pos hj, he hj.choose_spec]
  · intro j _ hj
    rw [dif_neg, measure_univ]
    rintro ⟨i, rfl⟩
    exact hj (by simp)

lemma peakLaw_map {m n : ℕ} {P : Measure (Fin m → ℝ)} (hP : PeakLaw A P)
    {f : (Fin m → ℝ) → Fin n → ℝ} (hf : Measurable f)
    (h : ∀ x, (∀ t, x t ∈ Icc 0 A) → ∀ t, f x t ∈ Icc 0 A) : PeakLaw A (P.map f) := by
  haveI := hP.prob
  refine ⟨inferInstance, ?_⟩
  have hS : MeasurableSet {x : Fin n → ℝ | ∀ t, x t ∈ Icc 0 A} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun t => measurable_pi_apply t measurableSet_Icc
  rw [ae_map_iff hf.aemeasurable hS]
  filter_upwards [hP.peak] with x hx
  exact h x hx

lemma isiLaw_rev {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (isiLaw l0 p0 p1 fun i => x i.rev).map (fun y i => y (Fin.rev i)) = isiLaw l0 p1 p0 x := by
  unfold isiLaw
  rw [pi_map_reindex _ Fin.rev_injective]
  congr 1; ext1 t
  congr 2
  unfold outMean
  simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  ring

/-- **Exact time reversal** with a free initial input. -/
theorem capFree_swap (n : ℕ) : capFree l0 p0 p1 A n = capFree l0 p1 p0 A n := by
  have key : ∀ p q : ℝ, capFree l0 p q A n ≤ capFree l0 q p A n := by
    intro p q
    unfold capFree
    refine ENNReal.div_le_div_right (iSup₂_le fun P hP => ?_) _
    haveI := hP.prob
    have hr : Measurable fun (x : Fin (n + 1) → ℝ) i => x (Fin.rev i) := by fun_prop
    exact (info_transfer P (isiChannel l0 q p n) (isiChannel l0 p q n) hr hr
      (fun x => by ext i; simp) (τ := fun y i => y (Fin.rev i)) (by fun_prop)
      fun x => isiLaw_rev x).trans
        (le_iSup₂_of_le _ (peakLaw_map hP hr fun x hx t => hx _) le_rfl)
  exact le_antisymm (key _ _) (key _ _)

lemma capN_mul {n : ℕ} (hn : 0 < n) : capN l0 p0 p1 A n * n =
    ⨆ (P : Measure (Fin n → ℝ)) (_ : PeakLaw A P), info P (isiChannelZero l0 p0 p1 n) :=
  ENNReal.div_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

lemma capFree_mul {n : ℕ} (hn : 0 < n) : capFree l0 p0 p1 A n * n =
    ⨆ (P : Measure (Fin (n + 1) → ℝ)) (_ : PeakLaw A P), info P (isiChannel l0 p0 p1 n) :=
  ENNReal.div_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

lemma isiLaw_tail {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (isiLaw l0 p0 p1 (startZero x)).map (fun y i => y (Fin.succ i)) = isiLaw l0 p0 p1 x := by
  unfold isiLaw
  rw [pi_map_reindex _ (Fin.succ_injective _)]
  rfl

/-- A free initial input is an ordinary input one step earlier: `n C_n^+ ≤ (n + 1) C_{n+1}`. -/
theorem capFree_le_capN {n : ℕ} (hn : 0 < n) :
    capFree l0 p0 p1 A n * n ≤ capN l0 p0 p1 A (n + 1) * (n + 1 : ℕ) := by
  rw [capFree_mul hn, capN_mul (Nat.succ_pos n)]
  refine iSup₂_le fun P hP => ?_
  haveI := hP.prob
  have h := info_transfer P (isiChannelZero l0 p0 p1 (n + 1)) (isiChannel l0 p0 p1 n)
    measurable_id measurable_id (fun _ => rfl) (τ := fun y i => y (Fin.succ i)) (by fun_prop)
    fun x => isiLaw_tail x
  rw [Measure.map_id] at h
  exact h.trans (le_iSup₂_of_le P hP le_rfl)

/-- Fixing the initial input cannot help: `C_n ≤ C_n^+`. -/
theorem capN_le_capFree (hA : 0 ≤ A) (n : ℕ) : capN l0 p0 p1 A n ≤ capFree l0 p0 p1 A n := by
  unfold capN capFree
  refine ENNReal.div_le_div_right (iSup₂_le fun P hP => ?_) _
  haveI := hP.prob
  refine (info_transfer P (isiChannel l0 p0 p1 n) (isiChannelZero l0 p0 p1 n)
    measurable_startZero (d := Fin.tail) (by unfold Fin.tail; fun_prop) (fun x => by
      simp [startZero]) measurable_id fun x => ?_).trans
        (le_iSup₂_of_le _ (peakLaw_map hP measurable_startZero fun x hx t => ?_) le_rfl)
  · rw [Measure.map_id]; rfl
  · refine Fin.cases ?_ (fun i => ?_) t
    · simpa [startZero] using hA
    · simpa [startZero] using hx i

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
