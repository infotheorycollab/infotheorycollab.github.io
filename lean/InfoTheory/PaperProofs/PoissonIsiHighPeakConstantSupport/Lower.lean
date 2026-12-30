import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.StepCost
import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Info

/-! The capacity lower bound for every block length and every peak. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

variable {p0 p1 r l0 A : ℝ} {psi : ℝ → ℝ}

lemma measurable_tsum_nat {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : Measurable fun a => ∑' i, f i a := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup fun F => Finset.measurable_sum F fun i _ => hf i

lemma measurable_consPair {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α) := by
  refine Measurable.of_eval fun t => ?_
  refine Fin.cases ?_ (fun i => ?_) t
  · simpa using measurable_fst
  · change Measurable fun c : α × (Fin n → α) => c.2 i
    exact (measurable_pi_apply i).comp measurable_snd

/-- Law of `n` steps of the input chain, as a kernel in the starting state. -/
def pathK (p0 p1 r : ℝ) (psi : ℝ → ℝ) : (n : ℕ) → Kernel ℝ (Fin n → ℝ)
  | 0 => Kernel.const ℝ (Measure.dirac Fin.elim0)
  | n + 1 => (stepK p0 p1 r psi ⊗ₖ Kernel.prodMkLeft ℝ (pathK p0 p1 r psi n)).map
      fun p => Fin.cons p.1 p.2

lemma pathK_markov (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (n : ℕ) :
    IsMarkovKernel (pathK p0 p1 r psi n) := by
  haveI := stepK_markov h h0 h1
  induction n with
  | zero => unfold pathK; infer_instance
  | succ n ih => unfold pathK; exact Kernel.IsMarkovKernel.map _ (measurable_consPair n)

lemma lintegral_pathK_succ (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (n : ℕ)
    (s : ℝ) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂pathK p0 p1 r psi (n + 1) s =
      ∫⁻ u, ∫⁻ x, f (Fin.cons u x) ∂pathK p0 p1 r psi n u ∂stepK p0 p1 r psi s := by
  haveI := stepK_markov h h0 h1
  haveI := pathK_markov h h0 h1 n
  rw [pathK, Kernel.lintegral_map _ (measurable_consPair n) _ hf,
    Kernel.lintegral_compProd _ _ _ (f := fun a => f (Fin.cons a.1 a.2))
      (hf.comp (measurable_consPair n))]
  rfl

/-- Input path with the starting state prepended. -/
def withStart {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons s x

lemma withStart_cons_castSucc {n : ℕ} (s u : ℝ) (x : Fin n → ℝ) (t : Fin n) :
    withStart s (Fin.cons u x : Fin (n + 1) → ℝ) t.succ.castSucc = withStart u x t.castSucc := by
  rw [Fin.castSucc_succ]; rfl

/-- Sum of a pair function along the chain. -/
def pathSum (g : ℝ → ℝ → ℝ≥0∞) {n : ℕ} (s : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∑ t, g (withStart s x t.castSucc) (x t)

lemma pathSum_cons (g : ℝ → ℝ → ℝ≥0∞) {n : ℕ} (s u : ℝ) (x : Fin n → ℝ) :
    pathSum g s (Fin.cons u x : Fin (n + 1) → ℝ) = g s u + pathSum g u x := by
  unfold pathSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, withStart_cons_castSucc]
  rfl

lemma measurable_withStart {n : ℕ} (t : Fin (n + 1)) :
    Measurable fun p : ℝ × (Fin n → ℝ) => withStart p.1 p.2 t :=
  (measurable_pi_apply t).comp (measurable_consPair n)

lemma measurable_pathSum {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable fun p : ℝ × (Fin n → ℝ) => pathSum g p.1 p.2 := by
  unfold pathSum
  refine Finset.measurable_sum _ fun t _ => ?_
  exact hg.comp ((measurable_withStart t.castSucc).prodMk
    ((measurable_pi_apply t).comp measurable_snd))

lemma lintegral_pathSum_le (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) {b : ℝ≥0∞}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∫⁻ u, g s u ∂stepK p0 p1 r psi s ≤ b) (n : ℕ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∫⁻ x, pathSum g s x ∂pathK p0 p1 r psi n s ≤ n * b := by
  haveI := stepK_markov h h0 h1
  induction n with
  | zero => intro s _; simp [pathSum]
  | succ n ih =>
    intro s hs
    haveI := pathK_markov h h0 h1 n
    have hm : ∀ u : ℝ, Measurable fun x : Fin n → ℝ => pathSum g u x := fun u =>
      (measurable_pathSum hg n).comp measurable_prodMk_left
    have hgs : Measurable fun u => g s u := hg.comp measurable_prodMk_left
    rw [lintegral_pathK_succ h h0 h1 n s (f := fun x => pathSum g s x)
      ((measurable_pathSum hg (n + 1)).comp measurable_prodMk_left)]
    calc _ = ∫⁻ u, (g s u + ∫⁻ x, pathSum g u x ∂pathK p0 p1 r psi n u)
          ∂stepK p0 p1 r psi s := by
          refine lintegral_congr fun u => ?_
          simp_rw [pathSum_cons]
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ ∫⁻ u, (g s u + n * b) ∂stepK p0 p1 r psi s := by
          refine lintegral_mono_ae ?_
          filter_upwards [stepK_mem h.cont s] with u hu
          gcongr
          exact ih u ⟨hu.1.le, hu.2⟩
      _ = ∫⁻ u, g s u ∂stepK p0 p1 r psi s + n * b := by
          rw [lintegral_add_left hgs]; simp
      _ ≤ b + n * b := by gcongr; exact hb s hs
      _ = _ := by push_cast; ring

lemma pathK_mem (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (n : ℕ) :
    ∀ s : ℝ, ∀ᵐ x ∂pathK p0 p1 r psi n s, ∀ t, x t ∈ Ioc (0 : ℝ) 1 := by
  have hS : ∀ n : ℕ, MeasurableSet {x : Fin n → ℝ | ∀ t, x t ∈ Ioc (0 : ℝ) 1} := fun n => by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun t => measurable_pi_apply t measurableSet_Ioc
  induction n with
  | zero => intro s; exact Filter.Eventually.of_forall fun x t => t.elim0
  | succ n ih =>
    intro s
    haveI := pathK_markov h h0 h1 n
    rw [ae_iff]
    have hc : MeasurableSet {x : Fin (n + 1) → ℝ | ¬ ∀ t, x t ∈ Ioc (0 : ℝ) 1} := (hS _).compl
    rw [← lintegral_indicator_one hc,
      lintegral_pathK_succ h h0 h1 n s (measurable_one.indicator hc)]
    refine (lintegral_eq_zero_iff' ?_).mpr ?_ 
    · exact (Measurable.lintegral_kernel_prod_right' (κ := pathK p0 p1 r psi n)
        ((measurable_one.indicator hc).comp (measurable_consPair n))).aemeasurable
    · filter_upwards [stepK_mem h.cont s] with u hu
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ih u] with x hx
      refine indicator_of_notMem ?_ _
      simp only [mem_setOf_eq, not_not]
      exact fun t => Fin.cases hu hx t

/-- Total loss along the path. -/
def totLoss (l0 p0 p1 A : ℝ) {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∑ t, loss l0 p0 p1 A (withStart s x t.castSucc) (x t) (y t)

lemma totLoss_cons {n : ℕ} (s u : ℝ) (x : Fin n → ℝ) (y : Fin (n + 1) → ℕ) :
    totLoss l0 p0 p1 A s (Fin.cons u x : Fin (n + 1) → ℝ) y =
      loss l0 p0 p1 A s u (y 0) + totLoss l0 p0 p1 A u x (Fin.tail y) := by
  unfold totLoss
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, withStart_cons_castSucc]
  rfl

lemma measurable_loss : Measurable fun p : (ℝ × ℝ) × ℕ => loss l0 p0 p1 A p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : (ℝ × ℝ) × ℕ => ((p.2 : ℕ) : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd
  unfold loss; fun_prop

lemma measurable_totLoss (n : ℕ) :
    Measurable fun p : (ℝ × (Fin n → ℝ)) × (Fin n → ℕ) =>
      totLoss l0 p0 p1 A p.1.1 p.1.2 p.2 := by
  unfold totLoss
  refine Finset.measurable_sum _ fun t _ => ?_
  have h1 : Measurable fun p : (ℝ × (Fin n → ℝ)) × (Fin n → ℕ) =>
      withStart p.1.1 p.1.2 t.castSucc := by
    have hf : Measurable (Prod.fst : (ℝ × (Fin n → ℝ)) × (Fin n → ℕ) → ℝ × (Fin n → ℝ)) :=
      measurable_fst
    have h := Measurable.comp (measurable_withStart t.castSucc) hf
    exact h
  have h2 : Measurable fun p : (ℝ × (Fin n → ℝ)) × (Fin n → ℕ) => p.1.2 t :=
    (measurable_pi_apply t).comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable fun p : (ℝ × (Fin n → ℝ)) × (Fin n → ℕ) => p.2 t :=
    (measurable_pi_apply t).comp measurable_snd
  have h := Measurable.comp (measurable_loss (l0 := l0) (p0 := p0) (p1 := p1) (A := A))
    ((h1.prodMk h2).prodMk h3)
  exact h

/-- The exponential test function, as a function of the starting state and the path. -/
def testFn (l0 p0 p1 A c : ℝ) {n : ℕ} (y : Fin n → ℕ) (s : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c - totLoss l0 p0 p1 A s x y))

lemma measurable_testFn (c : ℝ) {n : ℕ} (y : Fin n → ℕ) :
    Measurable fun p : ℝ × (Fin n → ℝ) => testFn l0 p0 p1 A c y p.1 p.2 := by
  have h1 := Measurable.comp (measurable_totLoss (l0 := l0) (p0 := p0) (p1 := p1) (A := A) n)
    ((measurable_id (α := ℝ × (Fin n → ℝ))).prodMk (measurable_const (a := y)))
  have h2 := (Real.measurable_exp.comp (h1.const_sub c)).ennreal_ofReal
  exact h2

/-- **Test function bound**, uniformly in the output block. -/
lemma path_test (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) (n : ℕ) : ∀ (y : Fin n → ℕ), ∀ s ∈ Icc (0 : ℝ) 1,
    ∫⁻ x, ENNReal.ofReal (Real.exp (n * gain p0 r A - totLoss l0 p0 p1 A s x y))
      ∂pathK p0 p1 r psi n s ≤ ENNReal.ofReal (psi 0 / psi s) := by
  induction n with
  | zero =>
    intro y s hs
    haveI := pathK_markov h h0 h1 0
    simp only [totLoss, Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_mul,
      sub_zero, Real.exp_zero, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div (h.pos s)).mpr (h.le_zero h0 h1 hs))
  | succ n ih =>
    intro y s hs
    haveI := pathK_markov h h0 h1 n
    set F : ℝ → ℝ≥0∞ := fun u => ∫⁻ x, testFn l0 p0 p1 A (n * gain p0 r A) (Fin.tail y) u x
      ∂pathK p0 p1 r psi n u with hFdef
    have hF : Measurable F := Measurable.lintegral_kernel_prod_right' (κ := pathK p0 p1 r psi n)
      (measurable_testFn (l0 := l0) (p0 := p0) (p1 := p1) (A := A) (n * gain p0 r A) (Fin.tail y))
    have hm : Measurable fun x : Fin (n + 1) → ℝ =>
        testFn l0 p0 p1 A (((n + 1 : ℕ) : ℝ) * gain p0 r A) y s x := by
      have h := Measurable.comp (measurable_testFn (l0 := l0) (p0 := p0) (p1 := p1) (A := A)
        (((n + 1 : ℕ) : ℝ) * gain p0 r A) y) (measurable_prodMk_left (x := s))
      exact h
    have e := lintegral_pathK_succ h h0 h1 n s hm
    change ∫⁻ x, testFn l0 p0 p1 A (((n + 1 : ℕ) : ℝ) * gain p0 r A) y s x
      ∂pathK p0 p1 r psi (n + 1) s ≤ _
    rw [e]
    refine le_trans (le_of_eq (lintegral_congr fun u => ?_))
      (step_test h h0 h1 hl hA hs (y 0) hF fun u hu => ih _ u ⟨hu.1.le, hu.2⟩)
    simp only [hFdef]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    unfold testFn
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, totLoss_cons]
    congr 2; push_cast; ring

/-- The channel seen from the normalized inputs `u = x / A`. -/
def unitChannel (l0 p0 p1 A : ℝ) (n : ℕ) : Kernel (Fin n → ℝ) (Fin n → ℕ) :=
  (isiChannelZero l0 p0 p1 n).comap (fun u t => A * u t) (by fun_prop)

instance (l0 p0 p1 A : ℝ) (n : ℕ) : IsMarkovKernel (unitChannel l0 p0 p1 A n) := by
  unfold unitChannel; infer_instance

lemma outMean_unit {n : ℕ} (u : Fin n → ℝ) (t : Fin n) :
    outMean l0 p0 p1 (startZero fun t => A * u t) t =
      l0 + p0 * (A * u t) + p1 * (A * withStart 0 u t.castSucc) := by
  have : ∀ i : Fin (n + 1), startZero (fun t => A * u t) i = A * withStart 0 u i := fun i =>
    Fin.cases (by simp [startZero, withStart]) (fun j => by simp [startZero, withStart]) i
  unfold outMean
  rw [this, this]; simp [withStart]

/-- Mean loss of one step, as an extended nonnegative number. -/
def stepLoss (l0 p0 p1 A s u : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (loss l0 p0 p1 A s u y)
    ∂poissonMeasure (l0 + p0 * (A * u) + p1 * (A * s)).toNNReal

lemma measurable_stepLoss :
    Measurable (Function.uncurry (stepLoss l0 p0 p1 A)) := by
  have e : Function.uncurry (stepLoss l0 p0 p1 A) = fun q : ℝ × ℝ => ∑' y : ℕ,
      ENNReal.ofReal (loss l0 p0 p1 A q.1 q.2 y) *
        poissonMeasure (l0 + p0 * (A * q.2) + p1 * (A * q.1)).toNNReal {y} := by
    ext q
    simp only [Function.uncurry, stepLoss, lintegral_countable']
  rw [e]
  refine measurable_tsum_nat fun y => Measurable.mul ?_ ?_
  · have h1 := Measurable.comp (measurable_loss (l0 := l0) (p0 := p0) (p1 := p1) (A := A))
      ((measurable_id (α := ℝ × ℝ)).prodMk (measurable_const (a := y)))
    exact h1.ennreal_ofReal
  · simp_rw [poissonMeasure_singleton]
    fun_prop

lemma lintegral_totLoss (hl : 0 ≤ l0) (hA : 0 < A) {n : ℕ} (u : Fin n → ℝ) :
    ∫⁻ y, ENNReal.ofReal (totLoss l0 p0 p1 A 0 u y) ∂unitChannel l0 p0 p1 A n u =
      pathSum (stepLoss l0 p0 p1 A) 0 u := by
  change ∫⁻ y, ENNReal.ofReal (totLoss l0 p0 p1 A 0 u y)
    ∂isiLaw l0 p0 p1 (startZero fun t => A * u t) = pathSum _ 0 u
  unfold totLoss pathSum isiLaw
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun t _ => loss_nonneg hl hA _ _ _]
  rw [lintegral_finsetSum _ fun t _ => measurable_of_countable _]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold stepLoss
  rw [← outMean_unit u t]
  exact (measurePreserving_eval (fun t => poissonMeasure
    (outMean l0 p0 p1 (startZero fun t => A * u t) t).toNNReal) t).lintegral_comp
      (f := fun k : ℕ => ENNReal.ofReal (loss l0 p0 p1 A (withStart 0 u t.castSucc) (u t) k))
      (measurable_of_countable _)

lemma measurable_totLoss_zero (n : ℕ) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℕ) => totLoss l0 p0 p1 A 0 p.1 p.2 := by
  have h := Measurable.comp (measurable_totLoss (l0 := l0) (p0 := p0) (p1 := p1) (A := A) n)
    (((measurable_const (a := (0 : ℝ))).prodMk
      (measurable_fst (α := Fin n → ℝ) (β := Fin n → ℕ))).prodMk measurable_snd)
  exact h

/-- The test function has mean at most one under the product of the marginals. -/
lemma test_prod_le (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) (n : ℕ) (Q : Measure (Fin n → ℕ)) [IsProbabilityMeasure Q] :
    ∫⁻ p, ENNReal.ofReal (Real.exp (n * gain p0 r A - totLoss l0 p0 p1 A 0 p.1 p.2))
      ∂(pathK p0 p1 r psi n 0).prod Q ≤ 1 := by
  haveI := pathK_markov h h0 h1 n
  have hm := (Real.measurable_exp.comp ((measurable_totLoss_zero (l0 := l0) (p0 := p0) (p1 := p1)
    (A := A) n).const_sub (n * gain p0 r A))).ennreal_ofReal
  have e := lintegral_prod_symm' (μ := pathK p0 p1 r psi n 0) (ν := Q) _ hm
  refine (le_of_eq e).trans ?_
  calc _ ≤ ∫⁻ _, 1 ∂Q := lintegral_mono fun y => by
        refine (path_test h h0 h1 hl hA n y 0 ⟨le_rfl, zero_le_one⟩).trans ?_
        rw [div_self (h.pos 0).ne', ENNReal.ofReal_one]
    _ = 1 := by simp

/-- **Lower bound for normalized inputs.** -/
lemma info_unit_ge (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) (n : ℕ) :
    ENNReal.ofReal (n * gain p0 r A) ≤
      info (pathK p0 p1 r psi n 0) (unitChannel l0 p0 p1 A n) +
        n * ENNReal.ofReal (1 / 2 + psi 0 / (r * psi 1) * lowConst l0 p0 / Real.sqrt A) := by
  haveI := pathK_markov h h0 h1 n
  have hE := measurable_totLoss_zero (l0 := l0) (p0 := p0) (p1 := p1) (A := A) n
  have key := le_klDiv_add_lintegral
    (pathK p0 p1 r psi n 0 ⊗ₘ unitChannel l0 p0 p1 A n)
    ((pathK p0 p1 r psi n 0).prod (unitChannel l0 p0 p1 A n ∘ₘ pathK p0 p1 r psi n 0)) hE
    (fun p => Finset.sum_nonneg fun t _ => loss_nonneg hl hA _ _ _) (n * gain p0 r A)
    (test_prod_le h h0 h1 hl hA n _)
  have hb : ∫⁻ p, ENNReal.ofReal (totLoss l0 p0 p1 A 0 p.1 p.2)
      ∂(pathK p0 p1 r psi n 0 ⊗ₘ unitChannel l0 p0 p1 A n) ≤
        n * ENNReal.ofReal (1 / 2 + psi 0 / (r * psi 1) * lowConst l0 p0 / Real.sqrt A) := by
    rw [Measure.lintegral_compProd hE.ennreal_ofReal]
    simp_rw [lintegral_totLoss hl hA]
    refine lintegral_pathSum_le h h0 h1 measurable_stepLoss (fun s hs => ?_) n 0
      ⟨le_rfl, zero_le_one⟩
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (step_cost h h0 h1 hl hA hs)
    filter_upwards [stepK_mem h.cont s] with u hu
    exact lintegral_loss hl h0 h1 hA hs.1 hu.1.le
  unfold info
  exact key.trans (add_le_add le_rfl hb)

/-- **Capacity lower bound**, for every block length `n ≥ 1` and every peak `A > 0`. -/
theorem capN_ge (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 2 * Real.log A + (Real.log (p0 * r) -
      1 / 2 * Real.log (2 * Real.pi * Real.exp 1)) -
        psi 0 / (r * psi 1) * lowConst l0 p0 / Real.sqrt A) ≤ capN l0 p0 p1 A n := by
  haveI := pathK_markov h h0 h1 n
  set P := pathK p0 p1 r psi n 0
  set c := psi 0 / (r * psi 1) * lowConst l0 p0 / Real.sqrt A with hc
  have hc0 : 0 ≤ c := by
    have := h.pos 0; have := h.pos 1; have := h.r_pos
    have : 0 ≤ lowConst l0 p0 := by unfold lowConst; positivity
    positivity
  have hscale : Measurable fun (u : Fin n → ℝ) t => A * u t := by fun_prop
  have hlaw : PeakLaw A (P.map fun u t => A * u t) := by
    refine ⟨inferInstance, ?_⟩
    have hS : MeasurableSet {x : Fin n → ℝ | ∀ t, x t ∈ Icc 0 A} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun t => measurable_pi_apply t measurableSet_Icc
    rw [ae_map_iff hscale.aemeasurable hS]
    filter_upwards [pathK_mem h h0 h1 n 0] with u hu t
    have := hu t
    exact ⟨mul_nonneg hA.le this.1.le, by nlinarith [this.2]⟩
  have htr : info P (unitChannel l0 p0 p1 A n) ≤
      info (P.map fun u t => A * u t) (isiChannelZero l0 p0 p1 n) :=
    info_transfer P _ _ hscale (d := fun x t => A⁻¹ * x t) (by fun_prop)
      (fun x => by ext t; field_simp) measurable_id fun x => by
        rw [Measure.map_id]; rfl
  have hI := info_unit_ge h h0 h1 hl hA n
  have helog : Real.log (2 * Real.pi * Real.exp 1) = Real.log (2 * Real.pi) + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  unfold capN
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n))]
  refine le_trans ?_ (le_iSup₂_of_le _ hlaw htr)
  have e1 : (n : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm
  rw [e1] at hI ⊢
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hI
  rw [← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
  have e2 : (1 / 2 * Real.log A + (Real.log (p0 * r) -
      1 / 2 * Real.log (2 * Real.pi * Real.exp 1)) - c) * n =
      n * gain p0 r A - n * (1 / 2 + c) := by
    rw [helog]; unfold gain; ring
  rw [e2, ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.mpr hI

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
