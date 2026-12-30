import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianList
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem3GaussianRKL

/-!
# Label-conditioned Gaussian moments and distortion

Each encoder cell contributes a finite measure which need not have
positive mass. Coordinatewise completion of squares and the triangle
inequality give lower bounds on the code distortion.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
open Classical

variable {d n : ℕ} {I : Type*} [Fintype I]

noncomputable def center (p : Measure (Word d n)) : Word d n :=
  fun t i => (∫ x,x t i ∂p)/p.real Set.univ

noncomputable def between (p : I → Measure (Word d n)) (i : Fin d) :=
  (∑ m,(p m).real Set.univ * power i (center (p m))) / n

lemma between_nonneg (p : I → Measure (Word d n)) (i : Fin d) : 0 ≤ between p i := by
  unfold between power
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg n)

private lemma square_shift {p : Measure (Word d n)} [IsFiniteMeasure p] (h : SquareInt p)
    (t : Fin n) (i : Fin d) (a : ℝ) :
    Integrable (fun x => (x t i-a)^2) p ∧
    (∫ x,(x t i-a)^2 ∂p) = (∫ x,(x t i)^2 ∂p) -
      (2*a)*(∫ x,x t i ∂p) + p.real Set.univ * a^2 := by
  have hi : Integrable (fun x => x t i) p :=
    ((memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable;unfold Word;fun_prop)).mpr (h t i)).integrable (by norm_num)
  have hij := hi.const_mul (2*a)
  have he : ∀ x : Word d n, (x t i-a)^2 = (x t i)^2 - (2*a)*x t i + a^2 := by
    intro x; ring
  simp_rw [he]
  refine ⟨((h t i).sub hij).add (integrable_const _),?_⟩
  rw [integral_add (show Integrable (fun x => (x t i)^2 - (2*a)*x t i) p from
      (h t i).sub hij) (integrable_const _),
    integral_sub (h t i) hij,integral_const,smul_eq_mul,integral_const_mul]

lemma center_mass (p : Measure (Word d n)) [IsFiniteMeasure p] (t : Fin n) (i : Fin d) :
    (∫ x,x t i ∂p) = p.real Set.univ * center p t i := by
  by_cases hz : p = 0
  · subst p
    simp
  have : NeZero p := ⟨hz⟩
  exact (mul_div_cancel₀ _ measureReal_univ_pos.ne').symm

lemma pythagoras {p : Measure (Word d n)} [IsFiniteMeasure p] (h : SquareInt p)
    (i : Fin d) (a : Word d n) :
    (∫ x,err i a x ∂p) = (∫ x,err i (center p) x ∂p) +
      p.real Set.univ * err i a (center p) := by
  unfold err
  rw [integral_finsetSum _ (fun t _ => (square_shift h t i (a t i)).1),
    integral_finsetSum _ (fun t _ => (square_shift h t i (center p t i)).1),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(square_shift h t i _).2,(square_shift h t i _).2,center_mass]
  ring

lemma cell_le {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {p : I → Measure X} (hp : ∑ m,p m = Q) (m : I) : p m ≤ Q := by
  rw [← hp]
  exact Finset.single_le_sum (f := p) (fun _ _ => bot_le) (Finset.mem_univ m)

lemma decomposition {Q : Measure (Word d n)} [IsFiniteMeasure Q] (h : SquareInt Q)
    (p : I → Measure (Word d n)) (hp : ∑ m,p m = Q) (i : Fin d) :
    avgPower Q i = avgError p (fun m => center (p m)) i + between p i := by
  have : ∀ m, IsFiniteMeasure (p m) := fun m => isFiniteMeasure_of_le _ (cell_le hp m)
  unfold avgPower avgError between
  rw [← add_div,← Finset.sum_add_distrib,← hp,integral_finsetSum_measure
    (fun m _ => (h.power i).mono_measure (cell_le hp m))]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simpa [err,power] using pythagoras (h.mono (cell_le hp m)) i 0

lemma distance_lower (p q : I → Measure (Word d n))
    (hm : ∀ m,(p m).real Set.univ = (q m).real Set.univ) (i : Fin d) :
    (Real.sqrt (between p i)-Real.sqrt (between q i))^2 ≤
      (∑ m, (q m).real Set.univ * err i (center (p m)) (center (q m))) / n := by
  let T := fun (x : I → Word d n) (j : I × Fin n) =>
    Real.sqrt ((q j.1).real Set.univ / n) * x j.1 j.2 i
  have hT : ∀ x : I → Word d n, ∑ j, (T x j)^2 =
      (∑ m, (q m).real Set.univ * power i (x m))/n := by
    intro x
    rw [Fintype.sum_prod_type,Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold power
    rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [T,mul_pow,Real.sq_sqrt (div_nonneg measureReal_nonneg (Nat.cast_nonneg n))]
    ring
  let X := fun m => center (p m)
  let Y := fun m => center (q m)
  have hX : ∑ j, (T X j)^2 = between p i := by
    rw [hT]
    unfold between
    simp_rw [hm]
    rfl
  have hY : ∑ j, (T Y j)^2 = between q i := hT Y
  have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (T X) (T Y)
  rw [hX,hY] at hh
  have he : ∑ j, (T (Y-X) j)^2 = ∑ j, (T Y j)^2 + ∑ j, (T X j)^2 -
      2 * ∑ j, T X j*T Y j := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T,Pi.sub_apply]
    ring
  rw [hT (Y-X),hX,hY] at he
  change _ ≤ (∑ m, (q m).real Set.univ * power i ((Y-X) m))/n
  rw [he,sub_sq,Real.sq_sqrt (between_nonneg _ _),Real.sq_sqrt (between_nonneg _ _)]
  linarith
lemma finiteScale {X : Type*} [MeasurableSpace X] (p q : Measure X)
    [IsFiniteMeasure p] [IsFiniteMeasure q] : IsFiniteMeasure (p Set.univ • q) := by
  constructor
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

lemma distortion_cell {p Q : Measure (Word d n)} [IsFiniteMeasure p]
    [IsProbabilityMeasure Q] (h : SquareInt p)
    (hQ : SquareInt ((p Set.univ) • Q)) (i : Fin d) :
    ENNReal.ofReal ((∫ x,err i (center p) x ∂p) +
      (∫ y,err i (center p) y ∂(p Set.univ • Q))) =
    ∫⁻ x, ∫⁻ y, ∑ t, ENNReal.ofReal ((x t i-y t i)^2) ∂Q ∂p := by
  have := finiteScale p Q
  let a := center p
  have hein : ∀ y : Word d n, (∫⁻ x, ∑ t, ENNReal.ofReal ((x t i-y t i)^2) ∂p) =
      ENNReal.ofReal (∫ x, err i a x ∂p) +
      p Set.univ * ENNReal.ofReal (err i a y) := by
    intro y
    have hnn : ∀ x z : Word d n, 0 ≤ err i z x :=
      fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he : ∀ x : Word d n, (∑ t,ENNReal.ofReal ((x t i-y t i)^2)) = ENNReal.ofReal (err i y x) :=
      fun _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal (h.err i y)
      (Eventually.of_forall (fun x => hnn x y)),pythagoras h i y,
      ENNReal.ofReal_add (integral_nonneg (fun x => hnn x _))
        (mul_nonneg measureReal_nonneg (hnn _ _)),
      ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal]
    have heq : err i y (center p) = err i a y := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact sub_sq_comm _ _
    rw [heq]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  simp_rw [hein]
  have hnn' : ∀ x : Word d n, 0 ≤ err i a x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ENNReal.ofReal_add (integral_nonneg hnn') (integral_nonneg hnn'),
    ofReal_integral_eq_lintegral_ofReal (hQ.err i a) (Eventually.of_forall hnn'),
    lintegral_smul_measure,lintegral_add_left measurable_const,lintegral_const,
    measure_univ (μ := Q),mul_one,lintegral_const_mul' _ _ (measure_ne_top _ _)]
  rfl

/-- Split a stochastic code by its message and seed labels and compare
the complete distortion against its within- and between-cell parts. -/
theorem extract_cells {R Rc D : ℝ} {Rd : WithTop ℝ}
    (C : GeneralCode (Fin d → ℝ) n R Rc Rd)
    {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (hn : 0 < n) (hRc : 0 ≤ Rc)
    (hQ : SquareInt (C.outputMeasure (vecGaussMeasure lam)))
    (hD : C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (D:EReal)) :
    ∃ p q : Fin C.M × Fin (floorPow2 n Rc) → Measure (Word d n),
      (∑ m, p m = law lam n) ∧
      (∀ k, ∑ m, (floorPow2 n Rc : ℝ≥0∞) • p (m,k) = law lam n) ∧
      (∑ m, q m = C.outputMeasure (vecGaussMeasure lam)) ∧
      (∀ a, q a = p a Set.univ • C.dec a) ∧
      (∑ i, (lam i + avgPower (C.outputMeasure (vecGaussMeasure lam)) i -
        2 * (Real.sqrt (between p i) * Real.sqrt (between q i)))) ≤ D := by
  let K := floorPow2 n Rc
  let A := Fin C.M × Fin K
  let M := law lam n
  let Q := C.outputMeasure (vecGaussMeasure lam)
  have : IsProbabilityMeasure M := by unfold M; infer_instance
  have : IsProbabilityMeasure Q := C.isProbabilityMeasure_outputMeasure _ hRc
  have hM := squareInt_of_kl (n := n) hl
    (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
  have hK : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (floorPow2_pos n hRc).ne'
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := by simp
  let w := fun (a : A) x => ENNReal.ofReal ((C.enc x a.2).pmf a.1)
  have hw : ∀ a, Measurable (w a) := fun a => (C.hEncMeas a.2 a.1).ennreal_ofReal
  let p := fun a => (K : ℝ≥0∞)⁻¹ • M.withDensity (w a)
  let q := fun a => (p a Set.univ) • C.dec a
  have hcol : ∀ k : Fin K, ∑ m,p (m,k) = (K : ℝ≥0∞)⁻¹ • M := by
    intro k
    unfold p
    rw [← Finset.smul_sum]
    congr 1
    ext S hS
    simp only [FunLike.coe_sum,Finset.sum_apply,withDensity_apply _ hS]
    rw [← lintegral_finsetSum _ (fun m _ => hw (m,k))]
    have he : ∀ x, ∑ m,w (m,k) x = 1 := by
      intro x
      unfold w
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => (C.enc x k).nonneg m),
        (C.enc x k).sum_one,ENNReal.ofReal_one]
    simp [he]
  have hp : ∑ a,p a = M := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [hcol,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞,smul_smul,ENNReal.mul_inv_cancel hK hKt,one_smul]
  have hq : ∑ a,q a = Q := by
    rw [Fintype.sum_prod_type]
    unfold Q GeneralCode.outputMeasure
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    unfold q p
    rw [smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rfl
  have hmass : ∀ a,(p a).real Set.univ = (q a).real Set.univ := by
    intro a
    have := C.hDecProb a
    simp [q,measureReal_def]
  refine ⟨p,q,hp,?_,hq,fun _ => rfl,?_⟩
  · intro k
    rw [← Finset.smul_sum,hcol,smul_smul,ENNReal.mul_inv_cancel hK hKt,one_smul]
  have : ∀ a, IsFiniteMeasure (p a) := fun a => isFiniteMeasure_of_le _ (cell_le hp a)
  have : ∀ a, IsFiniteMeasure (q a) := fun a => isFiniteMeasure_of_le _ (cell_le hq a)
  have hpi := fun a => hM.mono (cell_le hp a)
  have hqi := fun a => hQ.mono (cell_le hq a)
  let J := fun a i => (∫ x, err i (center (p a)) x ∂p a) +
      (∫ y, err i (center (p a)) y ∂q a)
  have hbound : ∀ i, lam i + avgPower Q i -
      2*(Real.sqrt (between p i)*Real.sqrt (between q i)) ≤ (∑ a,J a i)/n := by
    intro i
    have hX := decomposition hM p hp i
    rw [power_law hn hl] at hX
    have hY := decomposition hQ q hq i
    have hd := distance_lower p q hmass i
    rw [sub_sq, Real.sq_sqrt (between_nonneg _ _),Real.sq_sqrt (between_nonneg _ _)] at hd
    have hj : (∑ a,J a i)/n =
        avgError p (fun a => center (p a)) i + avgError q (fun a => center (q a)) i +
        (∑ a,(q a).real Set.univ * err i (center (p a)) (center (q a)))/n := by
      unfold avgError
      rw [← add_div,← add_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold J
      rw [pythagoras (hqi a) i (center (p a)),add_assoc]
    change avgPower Q i = _ at hY
    linarith
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hbound i).trans
  rw [← Finset.sum_div,Finset.sum_comm,div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm D]
  have hD0 : 0 ≤ D := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hD)
  unfold GeneralCode.distortion at hD
  rw [show (D:EReal) = (ENNReal.ofReal D).toEReal by rw [EReal.coe_ennreal_ofReal,max_eq_left hD0],
    EReal.coe_ennreal_le_coe_ennreal_iff,ENNReal.inv_mul_le_iff
      (by exact_mod_cast hn.ne') (by simp)] at hD
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hD0)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hJ : ∀ a i,0 ≤ J a i := fun _ _ => add_nonneg
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) hD
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun i _ => hJ a i),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  let a : A := (m,k)
  have := C.hDecProb a
  let g := fun i (x y : Word d n) => ∑ t, ENNReal.ofReal ((x t i-y t i)^2)
  have he : ∀ i, ENNReal.ofReal (J a i) = ∫⁻ x, ∫⁻ y,g i x y ∂C.dec a ∂p a :=
    fun i => distortion_cell (Q := C.dec a) (hpi a) (hqi a) i
  have hg : ∀ i, Measurable (Function.uncurry (g i)) := by
    intro i
    unfold Function.uncurry g
    fun_prop
  have hg' : ∀ i, Measurable (fun x => ∫⁻ y,g i x y ∂C.dec a) :=
    fun i => Measurable.lintegral_prod_right' (hg i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hJ a i)]
  simp_rw [he]
  rw [← lintegral_finsetSum _ (fun i _ => hg' i)]
  have he' : ∀ x, ∑ i, (∫⁻ y,g i x y ∂C.dec a) =
      ∫⁻ y, ∑ t,sqEuclidDist (x t) (y t) ∂C.dec a := by
    intro x
    rw [← lintegral_finsetSum _ (fun i _ => by unfold g; fun_prop)]
    refine lintegral_congr fun y => ?_
    unfold g sqEuclidDist
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
  simp_rw [he']
  unfold p
  rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (hw a)
    (Measurable.lintegral_prod_right' (f := fun z : Word d n × Word d n =>
      ∑ t,sqEuclidDist (z.1 t) (z.2 t)) (by unfold Word sqEuclidDist; fun_prop))]
  rfl

noncomputable def entropyCeiling (w : Fin d → ℝ) :=
  (1/2:ℝ) * ∑ i, Real.log (2*Real.pi*Real.exp 1*w i)

lemma entropy_form {lam v w : Fin d → ℝ}
    (hl : ∀ i, 0 < lam i) (hw : ∀ i, 0 < w i) :
    -entropyCeiling w + ∑ i,(1/2 * Real.log (2*Real.pi*lam i) + v i/(2*lam i)) =
      ∑ i,(v i/(2*lam i) - 1/2 + Real.log (lam i/w i)/2) := by
  unfold entropyCeiling
  rw [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hli := hl i
  have hwi := hw i
  rw [Real.log_mul (by positivity) hwi.ne',Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul (by positivity) hli.ne',Real.log_div hli.ne' hwi.ne']
  ring

/-- Full Gaussian reverse KL converse extraction from the stochastic code,
with no entropy regularity or external coding inputs. -/
theorem reverseKL_bridge {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    GaussRklCodeConverseBridge lam R Rc := by
  constructor
  intro m C D P hD hP
  let N := m+1
  let M := law lam N
  let Q := C.outputMeasure (vecGaussMeasure lam)
  let L := ENNReal.ofReal (Real.log 2)
  have hLf : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn : 0 < N := Nat.succ_pos _
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have : IsProbabilityMeasure Q := C.isProbabilityMeasure_outputMeasure _ hRc
  change ((N : ℝ≥0∞)⁻¹ * (klDiv Q M / L)).toEReal ≤ (P:EReal) at hP
  have hK := (not_congr EReal.coe_ennreal_eq_top_iff).mp (hP.trans_lt (EReal.coe_lt_top P)).ne
  have hdiv : klDiv Q M ≠ ⊤ := by
    intro hh
    rw [hh,ENNReal.top_div_of_ne_top hLf,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp))] at hK
    exact hK rfl
  rw [← EReal.coe_ennreal_toReal hK,EReal.coe_le_coe_iff,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast, ENNReal.toReal_div,
    show L.toReal = Real.log 2 from ENNReal.toReal_ofReal hlog.le, ← div_eq_inv_mul] at hP
  have hKL := (div_le_iff₀ hlog).mp ((div_le_iff₀ hn').mp hP)
  have hQi := squareInt_of_kl hl hdiv
  have hMi := squareInt_of_kl hl (show klDiv M M ≠ ⊤ by simp)
  obtain ⟨p,q,hp,hk,hq,_,hcost⟩ := extract_cells C hl hn hRc hQi hD
  let u := avgError p (fun a => center (p a))
  let v := avgPower Q
  let w := avgError q (fun a => center (q a))
  have hX : ∀ i, lam i = u i + between p i := by
    intro i
    have he := decomposition hMi p hp i
    rw [power_law hn hl] at he
    exact he
  have hY : ∀ i, v i = w i + between q i := decomposition hQi q hq
  have hMcard : (C.M : ℝ) ≤ 2^((N:ℝ)*R) :=
    (Nat.cast_le.mpr C.hM_le).trans (floorPow2_le N hR)
  obtain ⟨hu,hr⟩ := seed_budget hn (floorPow2_pos N hRc) hl hMcard p hp hk (fun a => center (p a))
  change ∀ i, 0 < u i at hu
  let B := Real.log 2*((N:ℝ)*(R+Rc))
  have hB : (Fintype.card (Fin C.M × Fin (floorPow2 N Rc)) : ℝ) ≤ Real.exp B := by
    unfold B
    rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_add,
      Real.rpow_add (by norm_num : (0:ℝ)<2),Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul hMcard (floorPow2_le N hRc) (by positivity) (by positivity)
  obtain ⟨hw,hwbound⟩ := variance_budget hn hl hB hdiv q hq (fun a => center (q a))
  change ∀ i, 0 < w i at hw
  have hwv : ∀ i, w i ≤ v i := fun i =>
    (le_add_of_nonneg_right (between_nonneg q i)).trans_eq (hY i).symm
  have hv := fun i => (hw i).trans_le (hwv i)
  have hzero : ∀ i, avgError (fun _ : Unit => Q) (fun _ => 0) i = v i := by
    intro i
    simp [avgError,v,avgPower,err,power]
  have hvbound := (variance_budget hn hl
    (show (Fintype.card Unit:ℝ) ≤ Real.exp 0 by simp) hdiv
    (fun _ : Unit => Q) (by simp) (fun _ => 0)).2
  simp only [hzero,add_zero] at hvbound
  let r := fun i => (1/2:ℝ)*log2 (lam i/u i)
  have hul : ∀ i, u i ≤ lam i := fun i =>
    (le_add_of_nonneg_right (between_nonneg p i)).trans_eq (hX i).symm
  have hr0 : ∀ i, 0 ≤ r i := by
    intro i
    unfold r log2
    exact mul_nonneg (by norm_num) (div_nonneg
      (Real.log_nonneg ((one_le_div (hu i)).mpr (hul i))) hlog.le)
  refine ⟨r, fun i => (1/2:ℝ)*log2 (v i/w i),v,w,
    fun i => Real.sqrt (between p i),fun i => Real.sqrt (between q i),
    entropyCeiling v, entropyCeiling w,hv,hw,hwv,hr0,hr,fun _ => rfl,
    le_rfl,le_rfl,?_,?_,fun _ => Real.sqrt_nonneg _,fun _ => Real.sqrt_nonneg _,?_,?_,hcost⟩
  · rw [entropy_form hl hv,div_le_iff₀ hlog]
    apply hvbound.trans
    rw [div_le_iff₀ hn']
    linarith
  · rw [entropy_form hl hw,div_le_iff₀ hlog]
    apply hwbound.trans
    rw [div_le_iff₀ hn']
    unfold B
    linarith
  · intro i
    have hi := hu i
    have hj := hl i
    have he : (2:ℝ)^(-(2*r i)) = u i/lam i := by
      unfold r log2
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
        show Real.log 2 * -(2*(1/2*(Real.log (lam i/u i)/Real.log 2))) =
          -Real.log (lam i/u i) by field_simp,
        Real.exp_neg,Real.exp_log (by positivity),inv_div]
    rw [Real.sq_sqrt (between_nonneg _ _),he,mul_sub,mul_one,mul_div_cancel₀ _ hj.ne']
    linarith [hX i]
  · intro i
    rw [Real.sq_sqrt (between_nonneg _ _)]
    linarith [hY i]

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
