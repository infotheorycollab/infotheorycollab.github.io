-- Legacy dependencies cannot be imported from a module.
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem1GaussianW2
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem4Gaussian

/-!
# Attainment of the vector Gaussian perception floor

A Shannon quantizer at a slightly smaller rate need not have uniform cell
masses. Round each cell down to a multiple of the reciprocal list size
and send the unmatched mass to the origin. The discarded source measure
has uniformly small normalized energy by truncation in each coordinate.
The resulting list can be sampled using exactly the available message and
seed alphabets. A diagonal selection gives the threshold itself, including
equality at the perception boundary. This construction targets feasibility
only, without a claim of optimal distortion.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness
open Classical

private theorem floor_split {N : ℕ} (hN : 0 < N) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    ∃ (a : ℕ) (t : ℝ≥0∞), t ≤ 1 ∧
      t * p = (N : ℝ≥0∞)⁻¹ * a ∧ (1 - t) * p ≤ (N : ℝ≥0∞)⁻¹ := by
  by_cases h0 : p = 0
  · exact ⟨0, 0, by simp [h0]⟩
  let a := ⌊(N : ℝ) * p.toReal⌋₊
  have h0N : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin := ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hp
  have ha : (a : ℝ≥0∞) ≤ N * p := by
    rw [← ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) hfin,
        ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact Nat.floor_le (by positivity)
  have hb : N * p ≤ 1 + (a : ℝ≥0∞) := by
    rw [← ENNReal.toReal_le_toReal hfin (by finiteness),
        ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_one,
        ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast, add_comm]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨a, ((N : ℝ≥0∞)⁻¹ * a) / p, ?_, ENNReal.div_mul_cancel h0 hp, ?_⟩
  · rwa [ENNReal.div_le_iff h0 hp, one_mul, ENNReal.inv_mul_le_iff h0N (by simp)]
  · rw [ENNReal.sub_mul (fun _ _ => hp), one_mul, ENNReal.div_mul_cancel h0 hp,
        tsub_le_iff_right, ← ENNReal.mul_le_mul_iff_right h0N (by simp),
        mul_add, ENNReal.mul_inv_cancel h0N (by simp), ENNReal.mul_inv_cancel_left h0N (by simp)]
    exact hb


private theorem replicate_list {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (a : I → ℕ) (b : ℕ) (y : I → X) (z : X)
    (h : ∑ i, a i + b = Fintype.card J) :
    ∃ f : J → X, (∑ j, Measure.dirac (f j)) =
      (∑ i, (a i : ℝ≥0∞) • Measure.dirac (y i)) + (b : ℝ≥0∞) • Measure.dirac z := by
  let K := (Σ i, Fin (a i)) ⊕ Fin b
  let e : J ≃ K := Fintype.equivOfCardEq (by simp [K, Fintype.card_sigma, h])
  let g : K → X := Sum.elim (fun i => y i.1) (fun _ => z)
  refine ⟨g ∘ e, ?_⟩
  change ∑ j, (fun i => Measure.dirac (g i)) (e j) = _
  rw [Equiv.sum_comp e (fun i => Measure.dirac (g i)), Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [g, Nat.cast_smul_eq_nsmul]

private lemma map_graph_sum {I X : Type*} [Fintype I] [MeasurableSpace X]
    (q : I → Measure X) (y : I → X) (ν : Measure X) (z : X)
    (g : X × X → X) (hg : Measurable g) :
    ((∑ i, (q i).map (fun x => (x, y i))) + ν.map (fun x => (x,z))).map g =
      (∑ i, (q i).map (fun x => g (x,y i))) + ν.map (fun x => g (x,z)) := by
  ext A hA
  rw [Measure.map_apply hg hA]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply]
  have H : ∀ (ρ : Measure X) (u : X), (ρ.map (fun x => (x,u))) (g ⁻¹' A) =
      (ρ.map (fun x => g (x,u))) A := by
    intro ρ u
    rw [Measure.map_apply (by fun_prop) (hg hA), Measure.map_apply (by fun_prop) hA]
    rfl
  simp only [H]

set_option maxHeartbeats 800000 in


/-- Fractionally split the cell measures, keeping the rounded share of each
cell at its reproduction point and mapping the rest to the fallback point. -/
private theorem uniformize {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (hJ : 0 < Fintype.card J) (μ : Measure X) [IsProbabilityMeasure μ]
    (p : I → Measure X) (hp : ∑ i, p i = μ)
    (y : I → X) (z : X) (c : X × X → ℝ≥0∞) (hc : Measurable c) :
    ∃ (f : J → X) (ν : Measure X) (π : Measure (X × X)),
      ν ≤ μ ∧ ν Set.univ ≤ (Fintype.card J : ℝ≥0∞)⁻¹ * Fintype.card I ∧
      IsCoupling μ ((Fintype.card J : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (f j)) π ∧
      ∫⁻ q, c q ∂π ≤ (∑ i, ∫⁻ x, c (x,y i) ∂p i) + ∫⁻ x, c (x,z) ∂ν := by
  let N := Fintype.card J
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hJ.ne'
  have hpfin : ∀ i, p i Set.univ ≠ ⊤ := by
    intro i
    have hle : p i ≤ μ := hp ▸ Finset.single_le_sum (f := p) (fun _ _ => bot_le) (Finset.mem_univ i)
    exact ne_top_of_le_ne_top (measure_ne_top μ _) (hle _)
  choose a t ht hq hw using fun i => floor_split hJ (p i Set.univ) (hpfin i)
  let q := fun i => t i • p i
  let ν := ∑ i, (1 - t i) • p i
  have hsum : (∑ i, q i) + ν = μ := by
    unfold ν q
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hp
    rw [← add_smul, add_tsub_cancel_of_le (ht i), one_smul]
  have hmass : (N : ℝ≥0∞)⁻¹ * ((∑ i, a i : ℕ) : ℝ≥0∞) + ν Set.univ = 1 := by
    have hh := congrArg (fun ρ : Measure X => ρ Set.univ) hsum
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply, q,
      smul_apply, smul_eq_mul, hq, measure_univ] at hh
    simpa only [Nat.cast_sum, Finset.mul_sum] using hh
  have hle : ∑ i, a i ≤ N := by
    have hh : (N : ℝ≥0∞)⁻¹ * ((∑ i, a i : ℕ) : ℝ≥0∞) ≤ 1 :=
      (le_self_add.trans hmass.le)
    rw [ENNReal.inv_mul_le_iff hN (by simp), mul_one] at hh
    exact_mod_cast hh
  let b := N - ∑ i, a i
  have hb : ∑ i, a i + b = N := Nat.add_sub_of_le hle
  have hν : ν Set.univ = (N : ℝ≥0∞)⁻¹ * b := by
    apply (ENNReal.add_right_inj (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN)
      (ENNReal.natCast_ne_top (∑ i, a i)))).mp
    rw [hmass, ← mul_add, ← Nat.cast_add, hb, ENNReal.inv_mul_cancel hN (by simp)]
  obtain ⟨f,hf⟩ := replicate_list (J := J) a b y z hb
  let π := (∑ i, (q i).map (fun x => (x, y i))) + ν.map (fun x => (x,z))
  have hfst : π.map Prod.fst = μ := by
    unfold π
    rw [map_graph_sum q y ν z _ measurable_fst]
    simp only [Measure.map_id']; exact hsum
  have hsnd : π.map Prod.snd = (N : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (f j) := by
    unfold π
    rw [map_graph_sum q y ν z _ measurable_snd, hf, smul_add, Finset.smul_sum]
    simp only [Measure.map_const, q, smul_apply, smul_eq_mul, hq, hν, smul_smul, N]
  have hπ : IsProbabilityMeasure π := by
    constructor
    have h := congrArg (fun ρ : Measure X => ρ Set.univ) hfst
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
  refine ⟨f,ν,π, ?_, ?_, ⟨hπ,hfst,hsnd⟩, ?_⟩
  · rw [← hsum]
    exact le_add_of_nonneg_left bot_le
  · unfold ν
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    refine (Finset.sum_le_sum (fun i _ => hw i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · unfold π
    rw [lintegral_add_measure, lintegral_finsetSum_measure,
        lintegral_map hc (by fun_prop)]
    apply add_le_add_left
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_map hc (by fun_prop)]
    unfold q
    rw [lintegral_smul_measure]
    exact mul_le_of_le_one_left' (ht i)

private theorem moment_finite {d : ℕ} (lam : Fin d → ℝ) :
    (∫⁻ x, sqEuclidDist x 0 ∂vecGaussMeasure lam) ≠ ⊤ := by
  have h : Integrable (fun x : Fin d → ℝ => ∑ i : Fin d, (x i - (0 : Fin d → ℝ) i) ^ 2)
      (vecGaussMeasure lam) := by
    apply integrable_finsetSum
    intro i _
    simp only [Pi.zero_apply, sub_zero]
    exact
      (integrable_comp_eval (μ := fun j => gaussianReal 0 (lam j).toNNReal)
        (i := i) (f := fun t : ℝ => t ^ 2) ((memLp_id_gaussianReal 2).integrable_sq))
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr h


private theorem iid_sum_integral {d n : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (f : (Fin d → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∑ t, f (x t) ∂GeneralCode.iidMeasure μ n) = n * ∫⁻ x, f x ∂μ := by
  rw [lintegral_finsetSum (f := fun (t : Fin n) (x : Fin n → Fin d → ℝ) => f (x t)) _
    (fun t _ => hf.comp (measurable_pi_apply t))]
  have h : ∀ t : Fin n, (∫⁻ x, f (x t) ∂GeneralCode.iidMeasure μ n) = ∫⁻ x, f x ∂μ :=
    fun t => (measurePreserving_eval (fun _ : Fin n => μ) t).lintegral_comp hf
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


/-- Uniform integrability of the average block energy over all submeasures
of the product source. The small-mass threshold is independent of length. -/
private theorem discarded_energy {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hμ : (∫⁻ x, sqEuclidDist x 0 ∂μ) ≠ ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (n : ℕ) (ν : Measure (Fin n → Fin d → ℝ)),
      ν ≤ GeneralCode.iidMeasure μ n → ν Set.univ ≤ δ →
      (∫⁻ x, ∑ t, sqEuclidDist (x t) 0 ∂ν) ≤ n * ENNReal.ofReal ε := by
  let f := fun x : Fin d → ℝ => sqEuclidDist x 0
  have hf : Measurable f := by unfold f sqEuclidDist; fun_prop
  let g := fun (k : ℕ) x => f x - k
  have hg : ∀ k, Measurable (g k) := fun k => hf.sub measurable_const
  have hlim : Tendsto (fun k => ∫⁻ x, g k x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      f hg (fun _ => Eventually.of_forall fun _ => tsub_le_self) hμ (by
        apply Eventually.of_forall
        intro x
        obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (show f x ≠ ⊤ from ENNReal.ofReal_ne_top)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with m hm
        exact (tsub_eq_zero_of_le (hk.le.trans (Nat.cast_le.mpr hm))).symm)
    simpa using h
  let e := ENNReal.ofReal (ε / 2)
  have he' : 0 < e := ENNReal.ofReal_pos.mpr (half_pos he)
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds he')).exists
  refine ⟨e / (k + 1), ENNReal.div_pos he'.ne' (by finiteness), ?_⟩
  intro n ν hν hδ
  have hsmall : (k : ℝ≥0∞) * ν Set.univ ≤ e := by
    calc
      _ ≤ ((k : ℝ≥0∞) + 1) * (e / (k + 1)) := mul_le_mul' le_self_add hδ
      _ = e := ENNReal.mul_div_cancel (by simp) (by finiteness)
  have hpoint : ∀ t : Fin n, (∫⁻ x, f (x t) ∂ν) ≤ ENNReal.ofReal ε := by
    intro t
    calc
      _ ≤ ∫⁻ x, (k : ℝ≥0∞) + g k (x t) ∂ν :=
        lintegral_mono fun x => le_add_tsub
      _ = (k : ℝ≥0∞) * ν Set.univ + ∫⁻ x, g k (x t) ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_const]
      _ ≤ e + ∫⁻ x, g k (x t) ∂GeneralCode.iidMeasure μ n :=
        add_le_add hsmall (lintegral_mono' hν le_rfl)
      _ ≤ e + e := by
        apply add_le_add_right
        exact ((measurePreserving_eval (fun _ : Fin n => μ) t).lintegral_comp (hg k)).le.trans hk.le
      _ = _ := by unfold e; rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  rw [lintegral_finsetSum (f := fun (t : Fin n) (x : Fin n → Fin d → ℝ) => f (x t)) _
    (fun t _ => hf.comp (measurable_pi_apply t))]
  refine (Finset.sum_le_sum fun i _ => hpoint i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


private theorem cost_triangle {d n : ℕ} (x y z : Fin n → Fin d → ℝ) :
    (∑ t, sqEuclidDist (x t) (y t)) ≤
      2 * (∑ t, sqEuclidDist (x t) (z t)) + 2 * ∑ t, sqEuclidDist (z t) (y t) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  unfold sqEuclidDist
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (x t i - 2 * z t i + y t i)]

private abbrev SeedList (n : ℕ) (R Rc Rd : ℝ) :=
  Fin (floorPow2 n R) × Fin (floorPow2 n Rc) × Fin (floorPow2 n Rd)

private lemma seed_pos {n : ℕ} {R Rc Rd : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    0 < Fintype.card (SeedList n R Rc Rd) := by
  simp only [SeedList, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_pos (floorPow2_pos n hR) (Nat.mul_pos (floorPow2_pos n hRc) (floorPow2_pos n hRd))

/-- An independent uniform message, together with both seeds, samples
the list exactly. In particular the code has a product joint law. -/
private theorem realize_list {n d : ℕ} {R Rc Rd : ℝ}
    (hR : 0 ≤ R) (_hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (f : SeedList n R Rc Rd → Fin n → Fin d → ℝ) :
    ∃ C : GeneralCode (Fin d → ℝ) n R Rc (Rd : ℝ),
      C.outputMeasure μ =
        (Fintype.card (SeedList n R Rc Rd) : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (f j) ∧
      C.distortion μ sqEuclidDist =
        ((n : ℝ≥0∞)⁻¹ * ∫⁻ x, ∫⁻ y, (∑ t, sqEuclidDist (x t) (y t))
          ∂C.outputMeasure μ ∂GeneralCode.iidMeasure μ n).toEReal := by
  let M := floorPow2 n R
  let K := floorPow2 n Rc
  let L := floorPow2 n Rd
  have hM : 0 < M := floorPow2_pos n hR
  have hL : 0 < L := floorPow2_pos n hRd
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let C : GeneralCode (Fin d → ℝ) n R Rc (Rd : ℝ) :=
    { M := M
      hM_pos := hM
      hM_le := le_rfl
      enc := fun _ _ => ProbDist.uniform
      hEncMeas := fun _ _ => measurable_const
      dec := fun mk => (L : ℝ≥0∞)⁻¹ • ∑ j : Fin L, Measure.dirac (f (mk.1,mk.2,j))
      hDecProb := by
        intro mk
        constructor
        simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
          measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        exact ENNReal.inv_mul_cancel (by exact_mod_cast hL.ne') (by simp)
      hRd := by
        intro r hr _
        have heq : Rd = r := WithTop.coe_injective hr
        subst r
        exact ⟨f,fun _ _ => rfl⟩ }
  let X := Fin n → Fin d → ℝ
  let P := GeneralCode.iidMeasure μ n
  have hP : IsProbabilityMeasure P := by unfold P GeneralCode.iidMeasure; infer_instance
  have he : ∀ x k m, ENNReal.ofReal ((C.enc x k).pmf m) = (M : ℝ≥0∞)⁻¹ := by
    intro x k m
    simp only [C, ProbDist.uniform, Fintype.card_fin, one_div,
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < M by positivity), ENNReal.ofReal_natCast]
  have hp : ∀ m k, C.msgSeedProb μ m k = (K : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹ := by
    intro m k
    unfold GeneralCode.msgSeedProb
    simp only [he, lintegral_const, show GeneralCode.iidMeasure μ n Set.univ = 1 from measure_univ,
      mul_one]
    rfl
  refine ⟨C, ?_, ?_⟩
  · unfold GeneralCode.outputMeasure
    simp only [hp, SeedList, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    change _ • ((L : ℝ≥0∞)⁻¹ • ∑ j : Fin L, Measure.dirac (f (m,k,j))) = _
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by simp)),
      ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
    unfold M K L
    ac_rfl
  · unfold GeneralCode.distortion GeneralCode.outputMeasure
    congr 2
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, hp, he, smul_eq_mul]
    have hm : ∀ (m : Fin C.M) (k : Fin K),
        Measurable fun x : X => ∫⁻ y, (∑ t, sqEuclidDist (x t) (y t)) ∂C.dec (m,k) := by
      intro m k
      have := C.hDecProb (m,k)
      exact Measurable.lintegral_prod_right' (f := fun p : X × X =>
        ∑ t, sqEuclidDist (p.1 t) (p.2 t)) (by unfold X sqEuclidDist; fun_prop)
    let w := fun (m : Fin C.M) (k : Fin K) (x : X) =>
      ((K : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) *
        ∫⁻ y, (∑ t, sqEuclidDist (x t) (y t)) ∂C.dec (m,k)
    have hw : ∀ m k, Measurable (w m k) := fun m k => measurable_const.mul (hm m k)
    rw [lintegral_finsetSum (f := fun m x => ∑ k, w m k x) _
      (fun m _ => Finset.measurable_fun_sum _ fun k _ => hw m k)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lintegral_finsetSum (f := w m) _ (fun k _ => hw m k)]
    unfold w
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_const_mul _ (hm m k), lintegral_const_mul _ (hm m k), mul_assoc]


private theorem quantizer_cells {n d : ℕ} {S : ℝ}
    (μ : Measure (Fin d → ℝ)) (C : GeneralCode (Fin d → ℝ) n S 0 (0 : ℝ)) :
    ∃ (p : Fin C.M → Measure (Fin n → Fin d → ℝ)) (y : Fin C.M → Fin n → Fin d → ℝ),
      (∑ i, p i) = GeneralCode.iidMeasure μ n ∧
      C.distortion μ sqEuclidDist =
        ((n : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ x, (∑ t, sqEuclidDist (x t) (y i t)) ∂p i).toEReal := by
  let P := GeneralCode.iidMeasure μ n
  let k : Fin (floorPow2 n 0) := ⟨0, floorPow2_pos _ le_rfl⟩
  have h1 : floorPow2 n 0 = 1 := by simp [floorPow2]
  let _ : Unique (Fin (floorPow2 n 0)) :=
    { default := k, uniq := by intro i; apply Fin.ext; have := i.isLt; unfold k; simp; omega }
  obtain ⟨g,hg⟩ := C.hRd 0 rfl le_rfl
  let y := fun i => g (i,k,k)
  let w := fun i x => ENNReal.ofReal ((C.enc x k).pmf i)
  have hw : ∀ i, Measurable (w i) := fun i => (C.hEncMeas k i).ennreal_ofReal
  let p := fun i => P.withDensity (w i)
  refine ⟨p, y, ?_, ?_⟩
  · ext A hA
    simp only [p, FunLike.coe_sum, Finset.sum_apply, withDensity_apply _ hA]
    rw [← lintegral_finsetSum _ fun i _ => hw i]
    have hsum : ∀ x, ∑ i, w i x = 1 := by
      intro x
      unfold w
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (C.enc x k).nonneg i),
        (C.enc x k).sum_one, ENNReal.ofReal_one]
    simp [hsum, P]
  · have hcast : (floorPow2 n 0 : ℝ≥0∞) = 1 := by exact_mod_cast h1
    have hdec : ∀ i, C.dec (i,k) = Measure.dirac (y i) := by
      intro i
      rw [hg, Fintype.sum_unique, hcast, inv_one, one_smul]
      rfl
    unfold GeneralCode.distortion
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_unique, hcast, inv_one, one_mul]
    unfold p
    rw [lintegral_withDensity_eq_lintegral_mul P (hw i) (by unfold sqEuclidDist; fun_prop)]
    apply lintegral_congr
    intro x
    change _ * (∫⁻ z, _ ∂C.dec (i,k)) = _
    rw [hdec, lintegral_dirac]
    rfl

/-- Even without source dependence in the encoder, a coupling with bounded
cost gives a finite operational distortion by two squared triangle bounds. -/
private theorem independent_cost {d n : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (Q : Measure (Fin n → Fin d → ℝ)) [IsProbabilityMeasure Q]
    (π : Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)))
    (hπ : IsCoupling (GeneralCode.iidMeasure μ n) Q π)
    {P : ℝ≥0∞} (hc : (∫⁻ p, (∑ t, sqEuclidDist (p.1 t) (p.2 t)) ∂π) ≤ n * P) :
    (n : ℝ≥0∞)⁻¹ * (∫⁻ x, ∫⁻ y, (∑ t, sqEuclidDist (x t) (y t))
      ∂Q ∂GeneralCode.iidMeasure μ n) ≤
        6 * (∫⁻ x, sqEuclidDist x 0 ∂μ) + 4 * P := by
  let X := Fin n → Fin d → ℝ
  let e := fun x : X => ∑ t, sqEuclidDist (x t) 0
  let E := ∫⁻ x, sqEuclidDist x 0 ∂μ
  have he : Measurable e := by unfold e sqEuclidDist X; fun_prop
  have hp : IsProbabilityMeasure (GeneralCode.iidMeasure μ n) := by
    unfold GeneralCode.iidMeasure; infer_instance
  have hm : (∫⁻ x, e x ∂GeneralCode.iidMeasure μ n) = n * E :=
    iid_sum_integral μ (fun x => sqEuclidDist x 0) (by unfold sqEuclidDist; fun_prop)
  have hsymm : ∀ x : X, (∑ t, sqEuclidDist 0 (x t)) = e x := by
    intro x
    simp [e, sqEuclidDist]
  have hQ : (∫⁻ y, e y ∂Q) ≤ 2 * (n * E) + 2 * (n * P) := by
    rw [← hπ.2.2, lintegral_map he measurable_snd]
    have hf : (∫⁻ p, e p.1 ∂π) = n * E := by
      rw [← lintegral_map he measurable_fst, hπ.2.1, hm]
    calc
      _ ≤ ∫⁻ p, 2 * e p.1 + 2 * ∑ t, sqEuclidDist (p.1 t) (p.2 t) ∂π := by
        apply lintegral_mono
        intro p
        have h := cost_triangle 0 p.2 p.1
        simp only [Pi.zero_apply, hsymm] at h
        exact h
      _ ≤ _ := by
        rw [lintegral_add_left (f := fun p : X × X => 2 * e p.1) (measurable_const.mul (he.comp measurable_fst)),
          lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp), hf]
        exact add_le_add le_rfl (mul_le_mul_right hc _)
  have hy : ∀ x : X, (∫⁻ y, (∑ t, sqEuclidDist (x t) (y t)) ∂Q) ≤
      2 * e x + 2 * (2 * (n * E) + 2 * (n * P)) := by
    intro x
    calc
      _ ≤ ∫⁻ y, 2 * e x + 2 * e y ∂Q := by
        apply lintegral_mono
        intro y
        have h := cost_triangle x y 0
        simp only [Pi.zero_apply, hsymm] at h
        exact h
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ he]
        exact add_le_add le_rfl (mul_le_mul_right hQ _)
  refine (mul_le_mul_right (lintegral_mono hy) _).trans ?_
  rw [lintegral_add_left (f := fun x => 2 * e x) (measurable_const.mul he), lintegral_const_mul _ he, hm,
    lintegral_const, measure_univ, mul_one]
  have eq : 2 * ((n : ℝ≥0∞) * E) + 2 * (2 * (n * E) + 2 * (n * P)) =
      n * (6 * E + 4 * P) := by ring
  rw [eq, ← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)


private theorem synthesize {d n : ℕ} (hn : 0 < n) {R Rc Rd S : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (C : GeneralCode (Fin d → ℝ) n S 0 (0 : ℝ))
    {P ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ ε)
    (hC : C.distortion μ sqEuclidDist ≤ (P : EReal))
    (htail : ∀ ν : Measure (Fin n → Fin d → ℝ),
      ν ≤ GeneralCode.iidMeasure μ n →
      ν Set.univ ≤ (Fintype.card (SeedList n R Rc Rd) : ℝ≥0∞)⁻¹ * C.M →
      (∫⁻ x, ∑ t, sqEuclidDist (x t) 0 ∂ν) ≤ n * ENNReal.ofReal ε) :
    ∃ B : GeneralCode (Fin d → ℝ) n R Rc (Rd : ℝ),
      B.distortion μ sqEuclidDist ≤
        (6 * (∫⁻ x, sqEuclidDist x 0 ∂μ) + 4 * ENNReal.ofReal (P+ε)).toEReal ∧
      generalPerW2 μ n (B.outputMeasure μ) ≤ ((P+ε : ℝ) : EReal) := by
  have hN : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : IsProbabilityMeasure (GeneralCode.iidMeasure μ n) := by
    unfold GeneralCode.iidMeasure; infer_instance
  let X := Fin n → Fin d → ℝ
  let c := fun p : X × X => ∑ t, sqEuclidDist (p.1 t) (p.2 t)
  have hc : Measurable c := by unfold X c sqEuclidDist; fun_prop
  obtain ⟨p,y,hp',hy⟩ := quantizer_cells μ C
  obtain ⟨f,ν,π,hν,hm,hπ,hcost⟩ :=
    uniformize (seed_pos (n := n) hR hRc hRd) _ p hp' y 0 c hc
  obtain ⟨B,hB,hD⟩ := realize_list hR hRc hRd μ f
  rw [← hB] at hπ
  have hcoe : ∀ a : ℝ, 0 ≤ a → (a : EReal) = (ENNReal.ofReal a).toEReal := by
    intro a ha
    rw [EReal.coe_ennreal_ofReal, max_eq_left ha]
  rw [hy, hcoe _ hP, EReal.coe_ennreal_le_coe_ennreal_iff,
    ENNReal.inv_mul_le_iff hN (by simp)] at hC
  have hcost' : (∫⁻ x, c x ∂π) ≤ n * ENNReal.ofReal (P + ε) := by
    rw [ENNReal.ofReal_add hP he, mul_add]
    rw [Fintype.card_fin] at hm
    exact hcost.trans (add_le_add hC (htail ν hν hm))
  refine ⟨B, ?_, ?_⟩
  · have := B.isProbabilityMeasure_outputMeasure μ hRc
    rw [hD, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact independent_cost μ _ π hπ hcost'
  · refine le_trans (sInf_le (s := { val : EReal | ∃ ρ : Measure (X × X),
        IsCoupling (GeneralCode.iidMeasure μ n) (B.outputMeasure μ) ρ ∧
        val = ((n : ℝ≥0∞)⁻¹ * ∫⁻ x, c x ∂ρ).toEReal }) ⟨π,hπ,rfl⟩) ?_
    rw [hcoe _ (add_nonneg hP he), EReal.coe_ennreal_le_coe_ennreal_iff,
      ENNReal.inv_mul_le_iff hN (by simp)]
    exact hcost'

private lemma seed_ratio {R Rc Rd S : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (hS : 0 ≤ S)
    (hgap : S < R+Rc+Rd) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (SeedList n R Rc Rd) : ℝ≥0∞)⁻¹ *
      floorPow2 n S ≤ δ := by
  obtain ⟨k,hk,hkδ⟩ := ENNReal.exists_nat_pos_inv_mul_lt ENNReal.one_ne_top hδ.ne'
  rw [mul_one] at hkδ
  have hlim := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hgap))
  filter_upwards [hlim.eventually (eventually_ge_atTop (8 * (k : ℝ)))] with n hn
  change 8 * (k : ℝ) ≤ (2 : ℝ) ^ ((R+Rc+Rd-S) * n) at hn
  have hs : k * floorPow2 n S ≤ Fintype.card (SeedList n R Rc Rd) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [SeedList, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) * S) :=
        mul_le_mul_of_nonneg_left (floorPow2_le n hS) (by positivity)
      _ ≤ ((2 : ℝ) ^ ((n : ℝ) * R) / 2) *
          ((2 : ℝ) ^ ((n : ℝ) * Rc) / 2 * ((2 : ℝ) ^ ((n : ℝ) * Rd) / 2)) := by
        have h0 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * S))
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (R+Rc+Rd-S) * n + n * S = n * R + (n * Rc + n * Rd) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h0
        linarith
      _ ≤ _ := mul_le_mul (floorPow2_gt_half n hR).le
        (mul_le_mul (floorPow2_gt_half n hRc).le (floorPow2_gt_half n hRd).le
          (by positivity) (by positivity)) (by positivity) (by positivity)
  refine le_trans ?_ hkδ.le
  rw [ENNReal.inv_mul_le_iff (by exact_mod_cast (seed_pos (n := n) hR hRc hRd).ne') (ENNReal.natCast_ne_top _),
      ← ENNReal.mul_le_mul_iff_left (by exact_mod_cast hk.ne' : (k : ℝ≥0∞) ≠ 0) (by simp),
      mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hk.ne') (by simp), mul_one, mul_comm]
  exact_mod_cast hs


/-- Pass from every positive tolerance at all sufficiently large lengths
to a single code sequence meeting a limsup constraint. -/
lemma diagonal_codes {A : ℕ → Type*} (hA : ∀ n, Nonempty (A n))
    (D P : ∀ n, A n → EReal) (B : EReal) (p : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ a : A n, D n a ≤ B ∧ P n a ≤ ((p + ε : ℝ) : EReal)) :
    ∃ a : ∀ n, A n, limsup (fun n => D n (a n)) atTop ≤ B ∧
      limsup (fun n => P n (a n)) atTop ≤ (p : EReal) := by
  classical
  let e := fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)
  let good := fun n k => ∃ a : A n, D n a ≤ B ∧ P n a ≤ ((p + e k : ℝ) : EReal)
  have hg : ∀ k, ∀ᶠ n in atTop, good n k := fun k => h (e k) (by unfold e; positivity)
  let m := fun n => Nat.findGreatest (good n) n
  let a := fun n => if h : good n (m n) then h.choose else Classical.choice (hA n)
  have ha : ∀ k, ∀ᶠ n in atTop, D n (a n) ≤ B ∧ P n (a n) ≤ ((p + e k : ℝ) : EReal) := by
    intro k
    filter_upwards [hg k, eventually_ge_atTop k] with n hn hn'
    have hm : good n (m n) := Nat.findGreatest_spec hn' hn
    have hk : k ≤ m n := Nat.le_findGreatest hn' hn
    simp only [a, dite_eq_left hm]
    refine ⟨hm.choose_spec.1,hm.choose_spec.2.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk))
  refine ⟨a, limsup_le_of_le (by isBoundedDefault) ((ha 0).mono fun n hn => hn.1), ?_⟩
  have ht : Tendsto (fun k => ((p + e k : ℝ) : EReal)) atTop (𝓝 (p : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa [e] using (tendsto_const_nhds (x := p)).add
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
  exact ge_of_tendsto ht (Eventually.of_forall fun k =>
    limsup_le_of_eventually_le ((ha k).mono fun n hn => hn.2))


/-- The vector perception threshold is attainable at finite distortion.
Only Shannon's ordinary rate-distortion achievability is used, at rates
strictly below the sum rate. The encoder can ignore its input. -/
theorem gauss_w2_floor_attainable {d : ℕ} {lam : Fin d → ℝ}
    {R Rc Rd : ℝ} (hlam : ∀ i, 0 < lam i)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (ht : 0 < R + Rc + Rd)
    (hRD : ∀ S, 0 ≤ S → S < R + Rc + Rd → CitedShannonRDGauss lam S) :
    ∃ D : ℝ, GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) D (gaussDR lam (R + Rc + Rd)) := by
  let T := R + Rc + Rd
  let μ := vecGaussMeasure lam
  let p := gaussDR lam T
  let E := ∫⁻ x, sqEuclidDist x 0 ∂μ
  let B := 6 * E + 4 * ENNReal.ofReal (p + 1)
  have hB : B ≠ ⊤ := by
    have hE : E ≠ ⊤ := moment_finite lam
    unfold B
    finiteness
  refine ⟨B.toReal, ?_⟩
  unfold GeneralAchievable
  rw [EReal.coe_ennreal_toReal hB]
  apply diagonal_codes (A := fun n => GeneralCode (Fin d → ℝ) (n+1) R Rc (Rd : ℝ))
    (D := fun n C => C.distortion μ sqEuclidDist)
    (P := fun n C => generalPerW2 μ (n+1) (C.outputMeasure μ))
  · intro n
    obtain ⟨C,_⟩ := realize_list (n := n+1) hR hRc hRd μ (fun _ => 0)
    exact ⟨C⟩
  intro ε hε
  let a := min ε 1 / 3
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a + a + a ≤ 1 := by unfold a; linarith [min_le_right ε 1]
  have hae : a + a + a ≤ ε := by unfold a; linarith [min_le_left ε 1]
  obtain ⟨η,hη,hη1,_,hDR⟩ := gauss_left_approx hlam ht.le (le_refl 0) ha
  let S := (1 - η)*T
  have hS : 0 ≤ S := mul_nonneg (by linarith) ht.le
  have hST : S < T := by unfold S; nlinarith [mul_pos hη ht]
  obtain ⟨Q,hQ⟩ := (hRD S hS hST).achievable
  obtain ⟨δ,hδ,hν⟩ := discarded_energy μ (moment_finite lam) ha
  filter_upwards [eventually_le_of_limsup_le ha hQ,
    (tendsto_add_atTop_nat 1).eventually (seed_ratio hR hRc hRd hS hST hδ)] with n hn hr
  have hD : (Q n).distortion μ sqEuclidDist ≤ ((p+a+a : ℝ) : EReal) :=
    hn.trans (EReal.coe_le_coe_iff.mpr (add_le_add hDR le_rfl))
  have hp : 0 ≤ p := by
    obtain ⟨u,_,_,hu⟩ := gaussDR_attained hlam ht.le
    unfold p
    rw [← hu]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (by positivity)
  obtain ⟨C,hC,hP⟩ := synthesize (Nat.succ_pos n) hR hRc hRd μ (Q n)
    (by positivity) ha.le hD (fun ν hle hm => hν (n+1) ν hle
      (hm.trans ((mul_le_mul_right (Nat.cast_le.mpr (Q n).hM_le) _).trans hr)))
  refine ⟨C,hC.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_),
    hP.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  · exact add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith)) _)
  · change p + a + a + a ≤ p + ε
    linarith


/-- The feasibility equivalence in Theorem 1, without the projection
or clipped two-step synthesis assumptions, including zero rates. -/
theorem gauss_w2_finite_iff {d : ℕ} {lam : Fin d → ℝ}
    {R Rc Rd P : ℝ} (hlam : ∀ i, 0 < lam i)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hRD : ∀ S, 0 ≤ S → S ≤ R + Rc + Rd → CitedShannonRDGauss lam S) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P ≠ ⊤ ↔
      gaussDR lam (R + Rc + Rd) ≤ P := by
  constructor
  · intro h
    by_contra! hlt
    exact h (gauss_w2_infeasible hR hRc hRd (hRD _ (by linarith) le_rfl) hlt)
  intro hp
  by_cases ht : 0 < R + Rc + Rd
  · obtain ⟨D,C,hD,hP⟩ := gauss_w2_floor_attainable hlam hR hRc hRd ht
      (fun S hS hST => hRD S hS hST.le)
    apply ne_top_of_le_ne_top (EReal.coe_ne_top D)
    exact sInf_le ⟨D,rfl,C,hD,hP.trans (EReal.coe_le_coe_iff.mpr hp)⟩
  · have he : R + Rc + Rd = R := by linarith
    rw [he] at hp
    rw [gauss_w2_classical _ hRc hp (hRD _ hR he.ge)]
    exact EReal.coe_ne_top _


end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
