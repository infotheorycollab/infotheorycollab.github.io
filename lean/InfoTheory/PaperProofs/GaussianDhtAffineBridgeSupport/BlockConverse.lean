import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.VecChain
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.WaterKKT
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Operational
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FiniteMessageKL

/-! # The converse for parallel Gaussian sources with opposite correlations -/

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- Standard bivariate normal law with correlation `ρ`. -/
def jointGauss (ρ : ℝ) : Measure (ℝ × ℝ) := stdNormal ⊗ₘ corrKernel ρ

instance (ρ : ℝ) : IsProbabilityMeasure (jointGauss ρ) := by unfold jointGauss; infer_instance

/-- A parallel Gaussian source: independent components, the `k`-th with correlation `ρ k`. -/
def parallelGauss {d : ℕ} (ρ : Fin d → ℝ) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (Measure.pi fun k => jointGauss (ρ k)).map fun z => (fun k => (z k).1, fun k => (z k).2)

instance {d : ℕ} (ρ : Fin d → ℝ) : IsProbabilityMeasure (parallelGauss ρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_unzip d).aemeasurable).mpr
    inferInstance

/-! ### Flattening blocks -/

/-- A finite real vector as a block. -/
def toVec : ∀ N : ℕ, (Fin N → ℝ) → Vec N
  | 0, _ => (() : Unit)
  | N + 1, x => ((x 0, toVec N fun i => x i.succ) : ℝ × Vec N)

/-- A block as a finite real vector. -/
def ofVec : ∀ N : ℕ, Vec N → Fin N → ℝ
  | 0, _ => fun i => i.elim0
  | N + 1, v => Fin.cons (α := fun _ => ℝ) (show ℝ × Vec N from v).1
      (ofVec N (show ℝ × Vec N from v).2)

theorem measurable_toVec : ∀ N : ℕ, Measurable (toVec N)
  | 0 => measurable_const
  | N + 1 => (measurable_pi_apply 0).prodMk ((measurable_toVec N).comp (by fun_prop))

theorem measurable_ofVec : ∀ N : ℕ, Measurable (ofVec N)
  | 0 => measurable_pi_iff.mpr fun i => i.elim0
  | N + 1 => by
      have h := measurable_ofVec N
      refine measurable_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (measurable_fst : Measurable (Prod.fst : ℝ × Vec N → ℝ))
      · exact ((measurable_pi_apply j).comp h).comp
          (measurable_snd : Measurable (Prod.snd : ℝ × Vec N → Vec N))

theorem ofVec_toVec : ∀ (N : ℕ) (x : Fin N → ℝ), ofVec N (toVec N x) = x
  | 0, x => funext fun i => i.elim0
  | N + 1, x => by
      have h := ofVec_toVec N fun i => x i.succ
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact congrFun h j

/-- The letterwise image of independent pairs is the block law followed by the letter channels. -/
theorem map_toVec_pi : ∀ (N : ℕ) (ρ : ℕ → ℝ),
    (Measure.pi fun i : Fin N => jointGauss (ρ i)).map
      (fun z => (toVec N fun i => (z i).1, toVec N fun i => (z i).2)) =
      vecLaw N ⊗ₘ vecKernel (fun i => corrKernel (ρ i)) N
  | 0, ρ => by
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      have hm : Measurable fun z : Fin 0 → ℝ × ℝ =>
          (toVec 0 fun i => (z i).1, toVec 0 fun i => (z i).2) :=
        ((measurable_toVec 0).comp (by fun_prop)).prodMk ((measurable_toVec 0).comp (by fun_prop))
      rw [lintegral_map hf hm, Measure.lintegral_compProd hf]
      change ∫⁻ _, f ((() : Unit), (() : Unit)) ∂_ =
        ∫⁻ a, ∫⁻ b, f (a, b) ∂(Kernel.id : Kernel Unit Unit) a ∂Measure.dirac (() : Unit)
      rw [lintegral_dirac, Kernel.id_apply, lintegral_dirac]; simp
  | N + 1, ρ => by
      have ih := map_toVec_pi N fun i => ρ (i + 1)
      let g : (Fin N → ℝ × ℝ) → Vec N × Vec N :=
        fun z => (toVec N fun i => (z i).1, toVec N fun i => (z i).2)
      have hg : Measurable g :=
        ((measurable_toVec N).comp (by fun_prop)).prodMk ((measurable_toVec N).comp (by fun_prop))
      let G : (Fin (N + 1) → ℝ × ℝ) → (ℝ × Vec N) × (ℝ × Vec N) :=
        fun z => (toVec (N + 1) fun i => (z i).1, toVec (N + 1) fun i => (z i).2)
      have hG : Measurable G :=
        ((measurable_toVec (N + 1)).comp (by fun_prop)).prodMk
          ((measurable_toVec (N + 1)).comp (by fun_prop))
      let KN := vecKernel (fun i => corrKernel (ρ (i + 1))) N
      change (Measure.pi fun i : Fin (N + 1) => jointGauss (ρ i)).map G =
        (stdNormal.prod (vecLaw N)) ⊗ₘ (corrKernel (ρ 0) ∥ₖ KN)
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      let sp : (ℝ × ℝ) × (Vec N × Vec N) → (ℝ × Vec N) × (ℝ × Vec N) :=
        fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
      have hsp : Measurable sp := by fun_prop
      have mp := measurePreserving_piFinSuccAbove
        (fun i : Fin (N + 1) => jointGauss (ρ i)) 0
      have e1 : ∫⁻ z, f (G z) ∂(Measure.pi fun i : Fin (N + 1) => jointGauss (ρ i)) =
          ∫⁻ q, f (sp (q.1, g q.2)) ∂((jointGauss (ρ 0)).prod
            (Measure.pi fun i : Fin N => jointGauss (ρ (i + 1)))) := by
        have h := mp.lintegral_comp (f := fun q => f (sp (q.1, g q.2)))
          (hf.comp (hsp.comp (measurable_fst.prodMk (hg.comp measurable_snd))))
        simp only [Fin.zero_succAbove, Fin.val_succ, Fin.val_zero] at h
        rw [← h]
        rfl
      have m1 : Measurable fun q : (ℝ × ℝ) × (Vec N × Vec N) => f (sp q) := hf.comp hsp
      have m2 : Measurable fun q : (ℝ × ℝ) × Vec N => ∫⁻ y', f (sp (q.1, (q.2, y'))) ∂KN q.2 :=
        Measurable.lintegral_kernel_prod_right'
          (κ := KN.comap (Prod.snd : (ℝ × ℝ) × Vec N → Vec N) measurable_snd)
          (f := fun q : ((ℝ × ℝ) × Vec N) × Vec N => f (sp (q.1.1, (q.1.2, q.2)))) (by fun_prop)
      have m3 : Measurable fun q : ℝ × ℝ => ∫⁻ x', ∫⁻ y', f (sp (q, (x', y'))) ∂KN x' ∂vecLaw N :=
        m2.lintegral_prod_right'
      rw [lintegral_map hf hG, e1, lintegral_prod _ (by fun_prop)]
      have e2 (p : ℝ × ℝ) : ∫⁻ z, f (sp (p, g z))
            ∂(Measure.pi fun i : Fin N => jointGauss (ρ (i + 1))) =
          ∫⁻ x', ∫⁻ y', f (sp (p, (x', y'))) ∂KN x' ∂vecLaw N := by
        rw [← lintegral_map (f := fun q => f (sp (p, q))) (by fun_prop) hg, ih,
          Measure.lintegral_compProd (by fun_prop)]
      simp_rw [e2]
      rw [jointGauss, Measure.lintegral_compProd m3, Measure.lintegral_compProd hf,
        lintegral_prod _ hf.lintegral_kernel_prod_right'.aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun x' => ?_
        rw [Kernel.parallelComp_apply, lintegral_prod _ (by fun_prop)]
      · have m4 : Measurable fun q : ℝ × Vec N => ∫⁻ y', f (sp ((x, q.1), (q.2, y'))) ∂KN q.2 :=
          m2.comp (by fun_prop : Measurable fun q : ℝ × Vec N => ((x, q.1), q.2))
        exact m4.aemeasurable

variable {d : ℕ}

/-- Extend component parameters periodically over a flattened block. -/
def cyc (ρ : Fin d → ℝ) (i : ℕ) : ℝ := if h : 0 < d then ρ ⟨i % d, Nat.mod_lt _ h⟩ else 0

theorem cyc_finProd (ρ : Fin d → ℝ) {n : ℕ} (p : Fin n × Fin d) :
    cyc ρ (finProdFinEquiv p : Fin (n * d)) = ρ p.2 := by
  have h : 0 < d := p.2.pos
  rw [cyc, dif_pos h]
  congr 1
  ext
  simp [finProdFinEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

/-- Flatten a block of vectors. -/
def flat (n d : ℕ) (x : Fin n → Fin d → ℝ) : Vec (n * d) :=
  toVec (n * d) fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- Undo `flat`. -/
def unflat (n d : ℕ) (v : Vec (n * d)) : Fin n → Fin d → ℝ :=
  fun i k => ofVec (n * d) v (finProdFinEquiv (i, k))

theorem measurable_flat (n d : ℕ) : Measurable (flat n d) :=
  (measurable_toVec _).comp (by fun_prop)

theorem measurable_unflat (n d : ℕ) : Measurable (unflat n d) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply _).comp (measurable_ofVec _)

theorem unflat_flat (n d : ℕ) (x : Fin n → Fin d → ℝ) : unflat n d (flat n d x) = x := by
  funext i k
  simp only [unflat, flat, ofVec_toVec, Equiv.symm_apply_apply]

/-- Independent blocks of independent pairs are one long block of independent pairs. -/
theorem map_flatten_pi (n : ℕ) (ρ : Fin d → ℝ) :
    (Measure.pi fun _ : Fin n => Measure.pi fun k => jointGauss (ρ k)).map
      (fun z (j : Fin (n * d)) => z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) =
      Measure.pi fun j : Fin (n * d) => jointGauss (cyc ρ j) := by
  have hm : Measurable fun (z : Fin n → Fin d → ℝ × ℝ) (j : Fin (n * d)) =>
      z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 := by fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun (z : Fin n → Fin d → ℝ × ℝ) (j : Fin (n * d)) =>
      z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ⁻¹' (univ.pi s) =
      univ.pi fun i => univ.pi fun k => s (finProdFinEquiv (i, k)) := by
    ext z
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h i k
      have h' := h (finProdFinEquiv (i, k))
      rwa [Equiv.symm_apply_apply] at h'
    · intro h j
      have h' := h (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h'
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (f := fun i k => jointGauss (ρ k) (s (finProdFinEquiv (i, k)))),
    ← finProdFinEquiv.prod_comp fun j => jointGauss (cyc ρ j) (s j)]
  exact Finset.prod_congr rfl fun p _ => by rw [cyc_finProd]

/-- The flattened block law of a parallel Gaussian source. -/
theorem map_flat_blockLaw (n : ℕ) (ρ : Fin d → ℝ) :
    (blockLaw (parallelGauss ρ) n).map (fun z => (flat n d z.1, flat n d z.2)) =
      vecLaw (n * d) ⊗ₘ vecKernel (fun i => corrKernel (cyc ρ i)) (n * d) := by
  have hmp : MeasurePreserving
      (fun (z : Fin n → Fin d → ℝ × ℝ) (i : Fin n) =>
        ((fun k => (z i k).1, fun k => (z i k).2) : (Fin d → ℝ) × (Fin d → ℝ)))
      (Measure.pi fun _ : Fin n => Measure.pi fun k => jointGauss (ρ k))
      (Measure.pi fun _ : Fin n => parallelGauss ρ) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_unzip d, rfl⟩
  have hf : Measurable fun z : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
      (flat n d z.1, flat n d z.2) :=
    ((measurable_flat n d).comp measurable_fst).prodMk ((measurable_flat n d).comp measurable_snd)
  have hV : Measurable fun z : Fin (n * d) → ℝ × ℝ =>
      (toVec (n * d) fun i => (z i).1, toVec (n * d) fun i => (z i).2) :=
    ((measurable_toVec _).comp (by fun_prop)).prodMk ((measurable_toVec _).comp (by fun_prop))
  rw [← map_toVec_pi, ← map_flatten_pi, blockLaw, ← hmp.map_eq,
    Measure.map_map (measurable_unzip n) hmp.measurable,
    Measure.map_map hf ((measurable_unzip n).comp hmp.measurable),
    Measure.map_map hV (by fun_prop)]
  rfl

/-! ### The message bound and the converse -/

/-- The joint law of the message and the flattened input block. -/
def messageLaw {M : ℕ} (n : ℕ) (enc : Kernel (Fin n → Fin d → ℝ) (Fin M)) :
    Measure (Fin M × Vec (n * d)) :=
  (vecLaw (n * d) ⊗ₘ enc.comap (unflat n d) (measurable_unflat n d)).map Prod.swap

section Message

variable {M n : ℕ} (enc : Kernel (Fin n → Fin d → ℝ) (Fin M)) [IsMarkovKernel enc]

instance : IsProbabilityMeasure (messageLaw n enc) :=
  (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr
    inferInstance

theorem messageLaw_snd : (messageLaw n enc).snd = vecLaw (n * d) := by
  rw [messageLaw, Measure.snd_map_swap, Measure.fst_compProd]

/-- A message with `M` values carries at most `log M` nats. -/
theorem klDiv_messageLaw_le (hM : 0 < M) :
    klDiv (messageLaw n enc) ((messageLaw n enc).fst.prod (vecLaw (n * d))) ≤
      ENNReal.ofReal (log M) := by
  let J := messageLaw n enc
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let U : Measure (Fin M) := uniformOn univ
  have hUp : IsProbabilityMeasure U := by
    exact isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hU (m : Fin M) : U {m} = (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := by
    simp only [U]
    rw [uniformOn_univ]
    simp [one_div]
  have h1 := DirtyPaperWiretapCapacity.finite_message_kl_uniform_le J U
    (by simpa using hM) hU
  rw [messageLaw_snd] at h1
  have h2 := klDiv_compProd_eq_add J.fst U J.condKernel (Kernel.const (Fin M) (vecLaw (n * d)))
  rw [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at h2
  rw [h2] at h1
  simpa using le_add_self.trans h1

set_option maxHeartbeats 800000 in
-- iterated kernel integrals over recursively defined block spaces
/-- The law of the message and the output, flattened. -/
theorem map_degrade_blockLaw (ρ : Fin d → ℝ) :
    (degrade enc (blockLaw (parallelGauss ρ) n)).map (fun q => (q.1, flat n d q.2)) =
      pushLast (vecKernel (fun i => corrKernel (cyc ρ i)) (n * d)) (messageLaw n enc) := by
  have hfl := measurable_flat n d
  have hm : Measurable fun q : Fin M × (Fin n → Fin d → ℝ) => (q.1, flat n d q.2) :=
    measurable_fst.prodMk (hfl.comp measurable_snd)
  let KN := vecKernel (fun i => corrKernel (cyc ρ i)) (n * d)
  let enc' := enc.comap (unflat n d) (measurable_unflat n d)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun q : Vec (n * d) × Vec (n * d) => ∫⁻ m, f (m, q.2) ∂enc' q.1 :=
    Measurable.lintegral_kernel_prod_right'
      (κ := enc'.comap (Prod.fst : Vec (n * d) × Vec (n * d) → Vec (n * d)) measurable_fst)
      (f := fun q : (Vec (n * d) × Vec (n * d)) × Fin M => f (q.2, q.1.2)) (by fun_prop)
  have m2 : Measurable fun p : Fin M × Vec (n * d) => ∫⁻ y, f (p.1, y) ∂KN p.2 :=
    Measurable.lintegral_kernel_prod_right'
      (κ := KN.comap (Prod.snd : Fin M × Vec (n * d) → Vec (n * d)) measurable_snd)
      (f := fun q : (Fin M × Vec (n * d)) × Vec (n * d) => f (q.1.1, q.2)) (by fun_prop)
  rw [lintegral_map hf hm, lintegral_degrade _ _
      (show Measurable fun q : Fin M × (Fin n → Fin d → ℝ) => f (q.1, flat n d q.2) from hf.comp hm), lintegral_pushLast _ _ hf]
  have e1 : ∫⁻ p, ∫⁻ m, f (m, flat n d p.2) ∂enc p.1 ∂blockLaw (parallelGauss ρ) n =
      ∫⁻ q, ∫⁻ m, f (m, q.2) ∂enc' q.1 ∂((blockLaw (parallelGauss ρ) n).map
        fun z => (flat n d z.1, flat n d z.2)) := by
    have m0 : Measurable fun z : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
        (flat n d z.1, flat n d z.2) :=
      (hfl.comp measurable_fst).prodMk (hfl.comp measurable_snd)
    rw [lintegral_map m1 m0]
    refine lintegral_congr fun p => ?_
    simp only [enc', Kernel.comap_apply, unflat_flat]
  refine e1.trans ?_
  rw [map_flat_blockLaw, Measure.lintegral_compProd m1, messageLaw,
    lintegral_map m2 measurable_swap, Measure.lintegral_compProd
      (show Measurable fun q : Vec (n * d) × Fin M => ∫⁻ y, f (q.swap.1, y) ∂KN q.swap.2 from
        m2.comp measurable_swap)]
  have hs : Measurable fun q : Vec (n * d) × Fin M => f (q.2, q.1) := hf.comp measurable_swap
  exact lintegral_congr fun x => lintegral_lintegral_swap (μ := KN x) (ν := enc' x)
    (f := fun y m => f (m, y)) hs.aemeasurable

end Message

variable {a b : Fin d → ℝ}

theorem parallelExponent_nonneg (ha : ∀ k, a k ^ 2 < 1) (hb : ∀ k, b k ^ 2 < 1) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ parallelExponent a b r := by
  have h := allocValue_le_parallelExponent ha hb hr (y := 0) ⟨fun _ => le_rfl, by simpa using hr⟩
  have e : allocValue a b 0 = 0 := by
    unfold allocValue
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [gaussianHanValue_one (a k) (hb k)]
  rwa [e] at h

/-- **Single-letter upper bound on the message divergence.** -/
theorem klDiv_message_le (ha : ∀ k, a k ^ 2 < 1) (hb : ∀ k, b k ^ 2 < 1)
    (hab : ∀ k, a k * b k ≤ 0) {r : ℝ} (hr : 0 ≤ r) {n M : ℕ}
    (enc : Kernel (Fin n → Fin d → ℝ) (Fin M)) [IsMarkovKernel enc]
    (hM : (M : ℝ) ≤ exp (n * r)) :
    klDiv (degrade enc (blockLaw (parallelGauss a) n))
        (degrade enc (blockLaw (parallelGauss b) n)) ≤
      ENNReal.ofReal (n * parallelExponent a b r) := by
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · obtain ⟨m⟩ := (enc fun _ _ => 0).nonempty_of_neZero
      exact m.elim0
    · exact h
  let J := messageLaw n enc
  have hX : J.snd = vecLaw (n * d) := messageLaw_snd enc
  have hle : klDiv J (J.fst.prod (vecLaw (n * d))) ≤ ENNReal.ofReal (n * r) := by
    refine (klDiv_messageLaw_le enc hM0).trans (ENNReal.ofReal_le_ofReal ?_)
    have := log_le_log (by exact_mod_cast hM0) hM
    rwa [log_exp] at this
  have hkl : klDiv J (J.fst.prod (vecLaw (n * d))) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨x, hx0, hx⟩ := sum_tangent_le ha hb hr
  let I (i : Fin n) (k : Fin d) : ℝ := (infoSeq (n * d) J (finProdFinEquiv (i, k))).toReal
  have hcyc (ρ : Fin d → ℝ) {p : ℝ → Prop} (h0 : p 0) (h : ∀ k, p (ρ k)) (i : ℕ) :
      p (cyc ρ i) := by
    unfold cyc; split_ifs
    · exact h _
    · exact h0
  have habc (i : ℕ) : cyc a i * cyc b i ≤ 0 := by
    unfold cyc; split_ifs
    · exact hab _
    · simp
  have hsum (F : ℕ → ℝ) : ∑ i ∈ Finset.range (n * d), F i =
      ∑ i : Fin n, ∑ k : Fin d, F (finProdFinEquiv (i, k)) := by
    rw [Finset.sum_range, ← finProdFinEquiv.sum_comp fun j => F j, Fintype.sum_prod_type]
  have hItot : ∑ i, ∑ k, I i k ≤ n * r := by
    have h1 := hsum fun i => (infoSeq (n * d) J i).toReal
    have h2 : ∑ i, ∑ k, I i k = ∑ i ∈ Finset.range (n * d), (infoSeq (n * d) J i).toReal := h1.symm
    rw [h2, ← ENNReal.toReal_sum fun i hi => infoSeq_ne_top hkl (Finset.mem_range.mp hi),
      sum_infoSeq]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hblock := klDiv_block_le (n * d) (cyc a) (cyc b) (cyc x)
    (hcyc a (p := fun y => y ^ 2 < 1) (by norm_num) ha)
    (hcyc b (p := fun y => y ^ 2 < 1) (by norm_num) hb) habc J hX hkl
  rw [hsum fun i => gaussianHanValue (cyc a i) (cyc b i) (exp (-2 * cyc x i)) +
    hanSlope (cyc a i) (cyc b i) (exp (-2 * cyc x i)) *
      ((infoSeq (n * d) J i).toReal - cyc x i)] at hblock
  simp only [cyc_finProd] at hblock
  have hfin := hblock.trans (ENNReal.ofReal_le_ofReal
    (hx n I (fun _ _ => ENNReal.toReal_nonneg) hItot))
  -- undo the flattening
  have hu : Measurable fun q : Fin M × Vec (n * d) => (q.1, unflat n d q.2) :=
    measurable_fst.prodMk ((measurable_unflat n d).comp measurable_snd)
  have hf : Measurable fun q : Fin M × (Fin n → Fin d → ℝ) => (q.1, flat n d q.2) :=
    measurable_fst.prodMk ((measurable_flat n d).comp measurable_snd)
  have hback (μ : Measure (Fin M × (Fin n → Fin d → ℝ))) :
      (μ.map fun q => (q.1, flat n d q.2)).map (fun q => (q.1, unflat n d q.2)) = μ := by
    rw [Measure.map_map hu hf]
    have : ((fun q : Fin M × Vec (n * d) => (q.1, unflat n d q.2)) ∘
        fun q : Fin M × (Fin n → Fin d → ℝ) => (q.1, flat n d q.2)) = id := by
      funext q; simp [unflat_flat]
    rw [this, Measure.map_id]
  rw [← hback (degrade enc (blockLaw (parallelGauss a) n)),
    ← hback (degrade enc (blockLaw (parallelGauss b) n)), map_degrade_blockLaw,
    map_degrade_blockLaw]
  exact (klDiv_map_le _ _ hu).trans hfin

/-- **Converse.** For parallel Gaussian sources with `a k * b k ≤ 0` in every component, no
exponent above the parallel exponent is achievable, even with randomized tests. -/
theorem parallel_converse (ha : ∀ k, a k ^ 2 < 1) (hb : ∀ k, b k ^ 2 < 1)
    (hab : ∀ k, a k * b k ≤ 0) {r E : ℝ} (hr : 0 ≤ r)
    (hE : RandAchievable (parallelGauss a) (parallelGauss b) r E) :
    E ≤ parallelExponent a b r :=
  le_of_randAchievable (parallelExponent_nonneg ha hb hr)
    (fun _ _ T hM => klDiv_message_le ha hb hab hr T.enc hM) hE

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
